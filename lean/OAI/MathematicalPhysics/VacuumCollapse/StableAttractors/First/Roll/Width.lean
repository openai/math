module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Basic

/-!
# Hard frequency box

`spread r` is a radius for the frequency support in cylinder coordinates.
Given explicitly in terms of run parameters and the chosen inner radius
parameter `r ≥ 1`: `[1/r,r]` is the band of plateau lengths we want
to cover, and `[1/(spread r),spread r]` is an allowance for the whole
propagation. Remains subpower if `r` is subpower. See `Flow` and `Solve`.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll

set_option autoImplicit false

/-- Outer hard frequency radius ample for plateaux. Frequency ratio
growth costs roughly `exp (T / depth^2)` up to powers of `bank`. -/
def spread [Trial] (r : ℝ) : ℝ :=
  max 1 ((bank^200 * Real.exp (T / (depth : ℝ)^2)) * r)

theorem one_le_spread [Trial] (r : ℝ) : 1 ≤ spread r :=
  le_max_left ..

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll
