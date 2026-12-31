module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Script
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalParam

/-!
# Prescriptions in calibration

Va2, Va3. First the `Firmware` (chosen by hardware); then the `Script`
(year inputs) which may depend on the firmware. There'll also be a
restriction on how these inputs are computed.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false

open Ultra Param

class Device where
  fw : Hy Firmware
  /-- Freeze-calendar variant, used for VI only. -/
  freeze : Bool := false

class Running [Device] : Prop where
  freeze_false : Device.freeze = false

class Frozen [Device] : Prop where
  freeze_true : Device.freeze = true

lemma running_or_frozen [Device] : Running ∨ Frozen := by
  cases h : Device.freeze
  · exact Or.inl ⟨h⟩
  · exact Or.inr ⟨h⟩

class DeviceOK [Device] : Prop where
  std_fw : Std YY Device.fw
  valid : Ev Device.fw.Valid

class Program where
  script : Hy Script

class ProgramOK [Device] [Program] : Prop where
  std_script : Std YY Program.script
  allows : Ev (Device.fw.Allows Program.script)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
