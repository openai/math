module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.GaugeFeedback
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.Input
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Receipt
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.StrataPoint

/-!
# The a priori estimate, nonstandard form

Two solution segments with the same reference Kerr and small data from
the initial slice: finite-speed truncated tubes of arbitrary duration,
uniform in truncation near scri. Take little-o data at one scale for the
second solution (gauging its errors relative to Kerr), and independently
at another scale for the difference.

Return parameter control and specific pointwise estimates sufficient
for closing the continuation argument and reading the settling outputs.
Only some of the decay available in the proof is included.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped Matrix Matrix.Norms.Elementwise ContDiff
sb_fix_matrix
open SmoothBranching.CEFE

open SmoothBranching.Ultra

class EstimatesAPI [Gauge.Ctrl] : Prop where
  compare (c : Ctx) (α : Hy ℝ) (ha : ∀ [UIdx], 0 < α) (hat : α ≺₀ 1)
    (driver : c.Feedback)
    (hd : c.err.Input c.N c.ε)
    (hs : c.s'.err.Input (c.N+60) α) :
    c.err.Param c.ε true c.d.last ∧ c.err.Receipt (c.N/3) c.ε

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
