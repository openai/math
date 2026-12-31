module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CompactAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.GaugeFeedback

/-!
# Recovery of connection errors after compact high estimates

At one fixed bootstrap level, assume the low estimates and the improved
slab estimates on intrinsic curvature derivatives, as well as the feedback
hypothesis on the two solutions (and initial estimates). Recover
improved compact-region estimates on coordinate jets. This works through any
order up to the level's ceiling (with the output at the top order restricted
to x ≤ 0.27).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge

set_option autoImplicit false

public class RecoveryAPI [Ctrl] : Prop where
  improve (c : Ctx) (t : c.d.Time) (l : Level) :
    c.Feedback →
    c.Soft t →
    c.err.Seed c.N c.ε →
    c.Recover l t

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge
