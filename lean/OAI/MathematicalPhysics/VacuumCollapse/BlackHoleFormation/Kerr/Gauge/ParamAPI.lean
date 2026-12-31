module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.Low
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.GaugeFeedback

/-!
# Parameter budget from low feedback estimates

For both the bounded and tiny phases. No parameter monitoring
needed to exit the bootstrap.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge

set_option autoImplicit false

class ParamAPI [Ctrl] : Prop where
  param (c : Ctx) (v : c.Feedback) {θ : Bool} {t : c.d.Time} (h : c.err.Low c.N c.ε θ t) :
    c.err.Param c.ε θ t

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge
