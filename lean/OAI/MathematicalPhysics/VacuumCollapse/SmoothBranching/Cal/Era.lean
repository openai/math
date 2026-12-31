module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchEngine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarParam

/-!
# Timetable bridge

From firmware and program directly to launch configuration;
calendar via `Param.cal`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
noncomputable section

open Param Ultra

variable [Device]

@[instance_reducible] def era [Running] : Hy Era := ⟨cal, inferInstance⟩

variable [Program]

@[instance_reducible] def config : Hy EngineConfig := ⟨Device.fw, Program.script⟩

variable [DeviceOK]

lemma ev_config [ProgramOK] : Ev (fun [_] => @ConfigValid config) := by
  filter_upwards [DeviceOK.valid, ProgramOK.allows] with _ h g
  exact @ConfigValid.mk config h g

lemma ev_era [Running] (hb : Ev (cal.b = Device.fw.bY)) {s : Hy BaseStation}
    (hP : Ev (s.P = cal.P)) : Ev (fun [_] => @Era.Valid era config s) := by
  filter_upwards [cal_P, hP, hb, cal_slip_pow] with _ hp hPb hb hs
  exact @Era.Valid.mk era config s hp hPb hb hs

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
