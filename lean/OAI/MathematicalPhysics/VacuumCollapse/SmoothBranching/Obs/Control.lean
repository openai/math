module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchEngine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ObsCalendarDefs

/-!
# Common rates

Calibrated parameters in the first-light formulas; fixed for the
whole run (and before launch).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs

set_option autoImplicit false
@[expose] public section

class Control where
  dials : Dials

class ControlOK [EngineConfig] [Control] : Prop where
  valid : Control.dials.Valid EngineConfig.fw

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs
