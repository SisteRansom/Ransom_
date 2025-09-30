#include <fltKernel.h>
#include <ntstrsafe.h>
#include <ntifs.h>

PFLT_FILTER gFilter;

/* Prototypes */
FLT_PREOP_CALLBACK_STATUS PreCreate(PFLT_CALLBACK_DATA Data, PCFLT_RELATED_OBJECTS FltObjects, PVOID* CompletionContext);
FLT_PREOP_CALLBACK_STATUS PreWrite(PFLT_CALLBACK_DATA Data, PCFLT_RELATED_OBJECTS FltObjects, PVOID* CompletionContext);
FLT_PREOP_CALLBACK_STATUS PreSetInfo(PFLT_CALLBACK_DATA Data, PCFLT_RELATED_OBJECTS FltObjects, PVOID* CompletionContext);

NTSTATUS DriverUnload(_In_ FLT_FILTER_UNLOAD_FLAGS Flags);
NTSTATUS InstanceSetup(PCFLT_RELATED_OBJECTS FltObjects, FLT_INSTANCE_SETUP_FLAGS Flags, DEVICE_TYPE VolumeDeviceType, FLT_FILESYSTEM_TYPE FsType);
NTSTATUS DriverEntry(PDRIVER_OBJECT DriverObject, PUNICODE_STRING RegistryPath);

/* Config (ajuste depois via Registry se quiser) */
#define WINDOW_MS                3000ULL
#define THRESH_WRITES            50
#define THRESH_RENAMES           10
#define THRESH_UNIQUE_FILES      30
#define THRESH_BYTES             (5ULL * 1024ULL * 1024ULL) // 5 MiB
#define MAX_TRACKED_PROCESSES    256
#define PROC_TAG                 'msrP' // Pool tag (reverso: 'Prsm' -> use algo consistente)

/* Estruturas */
typedef struct _PROC_STATS {
    HANDLE            Pid;
    BOOLEAN           Blocked;
    LARGE_INTEGER     WindowStartQpc;
    ULONG             Writes;
    ULONG             Renames;
    ULONG             UniqueFiles;
    ULONGLONG         Bytes;
    PFILE_OBJECT      LastFileObj;      // aproximação p/ unique files
    ULONG             UniqueFileBumps;  // contagem de trocas de arquivo
    LIST_ENTRY        Link;
} PROC_STATS, * PPROC_STATS;

/* Globals */
LIST_ENTRY gProcList;
KSPIN_LOCK gProcLock;
LONGLONG gQpcFreq = 0;

/* Helpers: tempo janela */
static __forceinline ULONGLONG NowMsQpc(void) {
    LARGE_INTEGER qpc;
    KeQueryPerformanceCounter(&qpc);
    // gQpcFreq guarda a frequência por segundo (QuadPart)
    if (gQpcFreq == 0) return 0;
    return (ULONGLONG)((qpc.QuadPart * 1000) / gQpcFreq);
}

static __forceinline BOOLEAN WindowExpired(PPROC_STATS ps, ULONGLONG nowMs) {
    if (!ps) return TRUE;
    ULONGLONG startMs = (ULONGLONG)((ps->WindowStartQpc.QuadPart * 1000) / gQpcFreq);
    return (nowMs - startMs) >= WINDOW_MS;
}

static VOID ResetWindow(PPROC_STATS ps) {
    if (!ps) return;
    ps->Writes = ps->Renames = ps->UniqueFiles = 0;
    ps->Bytes = 0;
    ps->LastFileObj = NULL;
    ps->UniqueFileBumps = 0;
    KeQueryPerformanceCounter(&ps->WindowStartQpc);
}

/* Proc table (lista simples + spinlock) */
static PPROC_STATS GetOrCreateStats(HANDLE pid) {
    KIRQL irql;
    PPROC_STATS it;

    KeAcquireSpinLock(&gProcLock, &irql);

    for (PLIST_ENTRY e = gProcList.Flink; e != &gProcList; e = e->Flink) {
        it = CONTAINING_RECORD(e, PROC_STATS, Link);
        if (it->Pid == pid) {
            KeReleaseSpinLock(&gProcLock, irql);
            return it;
        }
    }

    /* limitar número de processos rastreados */
    ULONG count = 0;
    for (PLIST_ENTRY e2 = gProcList.Flink; e2 != &gProcList; e2 = e2->Flink) count++;
    if (count >= MAX_TRACKED_PROCESSES) {
        KeReleaseSpinLock(&gProcLock, irql);
        return NULL;
    }

    it = (PPROC_STATS)ExAllocatePool2(POOL_FLAG_NON_PAGED | POOL_FLAG_UNINITIALIZED, sizeof(PROC_STATS), PROC_TAG);
    if (it) {
        RtlZeroMemory(it, sizeof(*it));
        it->Pid = pid;
        it->Blocked = FALSE;
        KeQueryPerformanceCounter(&it->WindowStartQpc);
        InsertHeadList(&gProcList, &it->Link);
    }

    KeReleaseSpinLock(&gProcLock, irql);

    return it;
}

static VOID MaybeCountUnique(PPROC_STATS ps, PFILE_OBJECT fo) {
    if (!ps) return;
    if (fo && fo != ps->LastFileObj) {
        ps->LastFileObj = fo;
        ps->UniqueFileBumps++;
        /* aproxime unique_files por “trocas de arquivo” */
        ps->UniqueFiles = ps->UniqueFileBumps;
    }
}

/* Checagem de extensões suspeitas (simplificada) */
static BOOLEAN IsSuspiciousExtension(PCUNICODE_STRING Name) {
    if (!Name || !Name->Buffer || Name->Length == 0) return FALSE;
    USHORT wcharCount = (USHORT)(Name->Length / sizeof(WCHAR));
    USHORT i;
    for (i = wcharCount; i > 0; --i) {
        if (Name->Buffer[i - 1] == L'.') {
            USHORT extLen = wcharCount - i;
            if (extLen >= 3) {
                UNICODE_STRING ext;
                ext.Buffer = &Name->Buffer[i];
                ext.Length = (USHORT)(extLen * sizeof(WCHAR));
                ext.MaximumLength = ext.Length;

                UNICODE_STRING sLocked, sCrypt, sCry, sEnc, sEncrypted;
                RtlInitUnicodeString(&sLocked, L"lokced");
                RtlInitUnicodeString(&sCrypt, L"crypt");
                RtlInitUnicodeString(&sCry, L"cry");
                RtlInitUnicodeString(&sEnc, L"enc");
                RtlInitUnicodeString(&sEncrypted, L"encrypted");

                if (RtlEqualUnicodeString(&ext, &sLocked, TRUE) ||
                    RtlEqualUnicodeString(&ext, &sCrypt, TRUE) ||
                    RtlEqualUnicodeString(&ext, &sCry, TRUE) ||
                    RtlEqualUnicodeString(&ext, &sEnc, TRUE) ||
                    RtlEqualUnicodeString(&ext, &sEncrypted, TRUE)) {
                    return TRUE;
                }

                /* se extensão muito longa, considera suspeita */
                if (extLen >= 6) return TRUE;
            }
            break;
        }
    }
    return FALSE;
}

/* Callbacks */
FLT_PREOP_CALLBACK_STATUS PreCreate(PFLT_CALLBACK_DATA Data, PCFLT_RELATED_OBJECTS FltObjects, PVOID* CompletionContext) {
    UNREFERENCED_PARAMETER(CompletionContext);
    UNREFERENCED_PARAMETER(FltObjects);

    HANDLE pid = PsGetCurrentProcessId();
    PPROC_STATS ps = GetOrCreateStats(pid);
    if (!ps) return FLT_PREOP_SUCCESS_NO_CALLBACK;

    if (ps->Blocked) {
        Data->IoStatus.Status = STATUS_ACCESS_DENIED;
        Data->IoStatus.Information = 0;
        return FLT_PREOP_COMPLETE;
    }
    return FLT_PREOP_SUCCESS_NO_CALLBACK;
}

FLT_PREOP_CALLBACK_STATUS PreWrite(PFLT_CALLBACK_DATA Data, PCFLT_RELATED_OBJECTS FltObjects, PVOID* CompletionContext) {
    UNREFERENCED_PARAMETER(CompletionContext);
    if (!Data || !FltObjects) return FLT_PREOP_SUCCESS_NO_CALLBACK;

    HANDLE pid = PsGetCurrentProcessId();
    PPROC_STATS ps = GetOrCreateStats(pid);
    if (!ps) return FLT_PREOP_SUCCESS_NO_CALLBACK;

    if (ps->Blocked) {
        Data->IoStatus.Status = STATUS_ACCESS_DENIED;
        Data->IoStatus.Information = 0;
        return FLT_PREOP_COMPLETE;
    }

    ULONGLONG nowMs = NowMsQpc();
    if (WindowExpired(ps, nowMs)) {
        ResetWindow(ps);
    }

    MaybeCountUnique(ps, FltObjects->FileObject);

    /* proteger caso Write param não exista */
    ULONG len = 0;
    if (Data->Iopb && Data->Iopb->Parameters.Write.Length) {
        len = Data->Iopb->Parameters.Write.Length;
    }

    ps->Writes++;
    ps->Bytes += (ULONGLONG)len;

    /* Heurística */
    if ((ps->Writes >= THRESH_WRITES && ps->UniqueFiles >= THRESH_UNIQUE_FILES) ||
        (ps->Bytes >= THRESH_BYTES)) {
        ps->Blocked = TRUE;
        DbgPrintEx(DPFLTR_DEFAULT_ID, DPFLTR_ERROR_LEVEL,
            "[RANSOM] PID %p bloqueado por WRITE pattern\n", pid);
        Data->IoStatus.Status = STATUS_ACCESS_DENIED;
        Data->IoStatus.Information = 0;
        return FLT_PREOP_COMPLETE;
    }

    return FLT_PREOP_SUCCESS_NO_CALLBACK;
}

FLT_PREOP_CALLBACK_STATUS PreSetInfo(PFLT_CALLBACK_DATA Data, PCFLT_RELATED_OBJECTS FltObjects, PVOID* CompletionContext) {
    UNREFERENCED_PARAMETER(CompletionContext);
    UNREFERENCED_PARAMETER(FltObjects);
    if (!Data) return FLT_PREOP_SUCCESS_NO_CALLBACK;

    HANDLE pid = PsGetCurrentProcessId();
    PPROC_STATS ps = GetOrCreateStats(pid);
    if (!ps) return FLT_PREOP_SUCCESS_NO_CALLBACK;

    if (ps->Blocked) {
        Data->IoStatus.Status = STATUS_ACCESS_DENIED;
        Data->IoStatus.Information = 0;
        return FLT_PREOP_COMPLETE;
    }

    if (!Data->Iopb) return FLT_PREOP_SUCCESS_NO_CALLBACK;

    FILE_INFORMATION_CLASS fic = Data->Iopb->Parameters.SetFileInformation.FileInformationClass;
    if (fic == FileRenameInformation || fic == FileRenameInformationEx) {
        ULONGLONG nowMs = NowMsQpc();
        if (WindowExpired(ps, nowMs)) {
            ResetWindow(ps);
        }
        ps->Renames++;

        PFILE_RENAME_INFORMATION fri =
            (PFILE_RENAME_INFORMATION)Data->Iopb->Parameters.SetFileInformation.InfoBuffer;
        if (fri && fri->FileNameLength > 0) {
            UNICODE_STRING newName;
            /* FileNameLength está em bytes */
            newName.Buffer = fri->FileName;
            newName.Length = (USHORT)fri->FileNameLength;
            newName.MaximumLength = (USHORT)fri->FileNameLength;
            if (IsSuspiciousExtension(&newName)) {
                ps->Blocked = TRUE;
                DbgPrintEx(DPFLTR_DEFAULT_ID, DPFLTR_ERROR_LEVEL,
                    "[RANSOM] PID %p bloqueado por rename suspeito\n", pid);
                Data->IoStatus.Status = STATUS_ACCESS_DENIED;
                Data->IoStatus.Information = 0;
                return FLT_PREOP_COMPLETE;
            }
        }

        if (ps->Renames >= THRESH_RENAMES) {
            ps->Blocked = TRUE;
            DbgPrintEx(DPFLTR_DEFAULT_ID, DPFLTR_ERROR_LEVEL,
                "[RANSOM] PID %p bloqueado por RENAMES\n", pid);
            Data->IoStatus.Status = STATUS_ACCESS_DENIED;
            Data->IoStatus.Information = 0;
            return FLT_PREOP_COMPLETE;
        }
    }

    return FLT_PREOP_SUCCESS_NO_CALLBACK;
}

/* Instance attach (aceitar todos volumes padrão) */
NTSTATUS InstanceSetup(PCFLT_RELATED_OBJECTS FltObjects,
    FLT_INSTANCE_SETUP_FLAGS Flags,
    DEVICE_TYPE VolumeDeviceType,
    FLT_FILESYSTEM_TYPE FsType) {
    UNREFERENCED_PARAMETER(FltObjects);
    UNREFERENCED_PARAMETER(Flags);
    UNREFERENCED_PARAMETER(VolumeDeviceType);
    UNREFERENCED_PARAMETER(FsType);
    return STATUS_SUCCESS;
}

/* Driver unload */
NTSTATUS DriverUnload(_In_ FLT_FILTER_UNLOAD_FLAGS Flags) {
    UNREFERENCED_PARAMETER(Flags);

    /* liberar lista de processos */
    KIRQL irql;
    KeAcquireSpinLock(&gProcLock, &irql);
    while (!IsListEmpty(&gProcList)) {
        PLIST_ENTRY e = RemoveHeadList(&gProcList);
        PPROC_STATS ps = CONTAINING_RECORD(e, PROC_STATS, Link);
        if (ps) ExFreePoolWithTag(ps, PROC_TAG);
    }
    KeReleaseSpinLock(&gProcLock, irql);

    if (gFilter) {
        FltUnregisterFilter(gFilter);
        gFilter = NULL;
    }

    DbgPrintEx(DPFLTR_DEFAULT_ID, DPFLTR_INFO_LEVEL, "[RANSOM] Minifilter descarregado\n");
    return STATUS_SUCCESS;
}

/* Callbacks registration */
CONST FLT_OPERATION_REGISTRATION Callbacks[] = {
    { IRP_MJ_CREATE,           0, PreCreate,  NULL },
    { IRP_MJ_WRITE,            0, PreWrite,   NULL },
    { IRP_MJ_SET_INFORMATION,  0, PreSetInfo, NULL },
    { IRP_MJ_OPERATION_END }
};

const FLT_REGISTRATION Registration = {
    sizeof(FLT_REGISTRATION),          // Size
    FLT_REGISTRATION_VERSION,          // Version
    0,                                  // Flags
    NULL,                               // ContextRegistration
    Callbacks,                          // OperationRegistration
    DriverUnload,                       // FilterUnloadCallback
    InstanceSetup,                      // InstanceSetupCallback
    NULL,                               // InstanceQueryTeardownCallback
    NULL,                               // InstanceTeardownStartCallback
    NULL,                               // InstanceTeardownCompleteCallback
    NULL,                               // GenerateFileNameCallback
    NULL,                               // NormalizeNameComponentCallback
    NULL                                // NormalizeContextCleanupCallback
};

NTSTATUS DriverEntry(PDRIVER_OBJECT DriverObject, PUNICODE_STRING RegistryPath) {
    UNREFERENCED_PARAMETER(RegistryPath);
    NTSTATUS status;
    LARGE_INTEGER freq;

    /* pegar frequência do QPC (quadpart = ticks por segundo) */
    KeQueryPerformanceCounter(&freq);
    gQpcFreq = freq.QuadPart;
    if (gQpcFreq == 0) {
        DbgPrintEx(DPFLTR_DEFAULT_ID, DPFLTR_ERROR_LEVEL, "[RANSOM] QPC frequency inválida\n");
        return STATUS_UNSUCCESSFUL;
    }

    InitializeListHead(&gProcList);
    KeInitializeSpinLock(&gProcLock);

    status = FltRegisterFilter(DriverObject, &Registration, &gFilter);
    if (!NT_SUCCESS(status)) {
        DbgPrintEx(DPFLTR_DEFAULT_ID, DPFLTR_ERROR_LEVEL, "[RANSOM] FltRegisterFilter falhou 0x%08x\n", status);
        return status;
    }

    status = FltStartFiltering(gFilter);
    if (!NT_SUCCESS(status)) {
        DbgPrintEx(DPFLTR_DEFAULT_ID, DPFLTR_ERROR_LEVEL, "[RANSOM] FltStartFiltering falhou 0x%08x\n", status);
        FltUnregisterFilter(gFilter);
        gFilter = NULL;
        return status;
    }

    DbgPrintEx(DPFLTR_DEFAULT_ID, DPFLTR_INFO_LEVEL, "[RANSOM] Minifilter iniciado\n");
    return STATUS_SUCCESS;
}