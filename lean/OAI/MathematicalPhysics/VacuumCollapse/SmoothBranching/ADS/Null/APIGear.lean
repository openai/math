module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIShell

/-!
# Constant in the tag estimate

Strengthens the assertion on estimating `P` in the shell partition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra RM Years

variable [Request] [Design] [Scene] [Pace] [Mosaic]

class StrongGear : Prop where
  bounds [Span] [GoodSpan] : Ev (∀ k : ℝ, 1 ≤ k → ∀ e ∈ tiles k, e.factor tT ≠ 0 →
    P e.center.1 / 8 ≤ e.G ∧ e.G ≤ 8 * P e.center.1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
