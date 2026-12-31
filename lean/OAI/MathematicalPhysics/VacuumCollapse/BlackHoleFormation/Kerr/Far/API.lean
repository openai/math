module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.GaugeFeedback
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.FarErr
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Receipt
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.Strata

/-!
# The two main end estimates

For a pair of solution segments: upgrading the far budget in a bootstrap,
and obtaining pointwise outputs from the upgraded budget. The second segment
has already been estimated, with a few more derivatives, against Kerr.

See `Far.Bridge` for the other (elementary) implications on far budgets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

class EstimateAPI : Prop where
  close [Gauge.Ctrl] (c : Ctx) (t : c.d.Time)
    (driver : c.Feedback)
    (init : c.err.Far c.N c.ε true 0)
    (budget : c.err.Far c.N c.ε false t)
    (compact : ∀ l, c.err.Compact c.N c.ε true t l)
    (param : c.err.Param c.ε true t)
    (budget' : c.s'.err.Far (c.N+20) 1 true t)
    (param' : c.s'.err.Param 1 true t) :
    c.err.Far c.N c.ε true t
  receipt [Gauge.Ctrl] (c : Ctx)
    (driver : c.Feedback)
    (budget : c.err.Far c.N c.ε true c.d.last)
    (param : c.err.Param c.ε true c.d.last)
    (budget' : c.s'.err.Far (c.N+20) 1 true c.d.last)
    (param' : c.s'.err.Param 1 true c.d.last)
    (central : c.err.Central (c.N/3) c.ε) :
    c.err.Receipt (c.N/3) c.ε

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far
