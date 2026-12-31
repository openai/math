module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Script
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Calendar.CodeCalendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerBase

/-!
# Configuring a run

Additional parameters recording calibration choices, in particular for
prescription. In the prescription result, the firmware will be chosen
before specifying the script; here we simply record both as ambient parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section

open Filter

class EngineConfig where
  fw : Firmware
  script : Script

open EngineConfig

class ConfigValid [EngineConfig] : Prop where
  valid : fw.Valid
  allows : fw.Allows script

class Era where
  cal : Calendar
  runs : cal.Runs

attribute [instance] Era.runs

open Era

class Era.Valid [Era] [EngineConfig] [BaseStation] : Prop where
  period : cal.P = fw.P * Real.log 2
  aligned : BaseStation.P = cal.P
  b : cal.b = fw.bY
  slip : ∀ᶠ y in atTop, cal.slip y ≤ y^2

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
