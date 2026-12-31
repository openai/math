module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.ESeal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.PinRecord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.GateReport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.CalLaunchPoint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.EScene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.RedReady
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.AttachReady
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationParams
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Engine.LaunchCalibration

/-!
# Conclusion of ultrapower calibration

Collect the classical exports for a `Program`; these hold
simultaneously since each holds on a large set.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false

section

open Ultra Engine

variable [Target] [Fork] [Device] [Running] [DeviceOK] [Program]
  [Stab.Bench] [Stab.Scope] [Stab.Stock] [Stab.StockParams]
  [ELog] [EReport]

private theorem timetable : Ev (fun [_] => @Era.Valid era config ELog.base) :=
  ev_era (Stab.StockParams.bY.mono Eq.symm) (EReport.ev.mono (by rintro _ ⟨_, _, _, per, _⟩; exact per))

variable [ProgramOK] [ILog] [IReport] [GateOK] [RedReady] [LaunchPoint]
  [PinRecord] [AttachLog] [AttachReady] [RollOK]

public theorem concludeA [ClosedCase] [EScene] : ConcludesA where
  ev := by
    have h := ClosedCase.eq
    filter_upwards [ev_config, timetable, EReport.ev, IReport.ev, GateOK.ev, PinRecord.ev,
      RedReady.ready, LaunchPoint.ev, AttachReady.ev, RollOK.ev, EScene.ev h]
      with _ conf time e i gate pin red launch attach roll scene P k
    obtain ⟨start, ready⟩ := red
    obtain ⟨flag, setup, place⟩ := attach
    obtain ⟨d, sd, calib, good, _⟩ := scene
    obtain ⟨⟨base, ib, eb, compat, schedule⟩, closed, stop, _⟩ := e
    obtain ⟨api, ser, track, _⟩ := i
    exact @k config era ELog.base ELog.gauge ELog.core ELog.pin ELog.issue ILog.series
      ILog.scene ILog.service start AttachLog.setup
      conf time base api ib ser eb compat (@schedule ILog.scene ILog.proto track)
      pin gate launch ready setup place roll
      (closed h) (@Attach.RoundCase.mk AttachLog.setup (flag.trans h)) d sd calib good rfl rfl

public theorem concludeC [CreasedCase] [CPU.Annual] [Stab.Venue] [CoreSeed] [ESeal] :
    ConcludesC where
  ev := by
    have h := CreasedCase.eq
    filter_upwards [ev_config, timetable, EReport.ev, IReport.ev, GateOK.ev, PinRecord.ev,
      RedReady.ready, LaunchPoint.ev, AttachReady.ev, RollOK.ev, ESeal.ev]
      with _ conf time e i gate pin red launch attach roll stamp P k
    obtain ⟨start, ready⟩ := red
    obtain ⟨flag, setup, place⟩ := attach
    obtain ⟨⟨base, ib, eb, compat, schedule⟩, closed, stop, _⟩ := e
    obtain ⟨api, ser, track, _⟩ := i
    obtain ⟨_, cage, cageC, _⟩ := stamp
    exact @k config era ELog.base ELog.gauge ELog.core ELog.pin ELog.issue ILog.series
      ILog.scene ILog.service start AttachLog.setup
      conf time base api ib ser eb compat (@schedule ILog.scene ILog.proto track)
      pin gate launch ready setup place roll
      (stop h) (@Attach.CreaseCase.mk AttachLog.setup (flag.trans h))
      (@Merger.FullPinClass.mk ELog.pin (cage.trans (cageC h))) rfl rfl

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cal.concludeA SmoothBranching.Cal.concludeC

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
