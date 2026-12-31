module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.Low
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.GaugeFeedback

/-!
# Low order improvement via ancient rigidity

The quantitative estimate proved by extraction and ancient classification:
the low derivative bounds (with one spare derivative) upgrade to little-oh.
This is on the compact region, but to pass to the ancient limit we also use
a uniform far-field bound on the Weyl error.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

@[expose] public section

class ExtractAPI [Gauge.Ctrl] : Prop where
  improve (c : Ctx) (t : c.d.Time) (hf : c.Feedback)
    (seed : c.err.Seed c.N c.ε)
    (low' : c.s'.err.Low (c.N+60) 1 true t)
    (param' : c.s'.err.Param 1 true t)
    (low : c.err.Low (c.N+1) c.ε false t)
    (param : c.err.Param c.ε false t)
    (far : c.err.Thin c.ε t) :
    c.err.Low c.N c.ε true t

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
