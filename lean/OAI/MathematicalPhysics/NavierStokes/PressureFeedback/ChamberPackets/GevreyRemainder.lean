module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Setup

import OAI.Analysis.Calculus.JetBounds.GevreyOrder
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Prices

/-!
# Analytic jet bounds from a Gevrey background and a remainder

The construction and test radii in the chamber estimates are
`[510]⁻¹` and `[700]⁻¹`. To bound the full field `f`, write it as a
Gevrey-two background `g` plus a remainder controlled at unit radius.

Suppose the background bound is `R` and the remainder bound is `R + A`
on a set. At the construction radius we obtain the bound
`[511] * R + A` on the unit-radius jets of `f`, through any order `k ≤ 96`
for which the remainder is controlled. At the test radius, the
corresponding bound is `[701] * R + A`.

The additive allowance `A` can be chosen separately on each set. For
example, a global remainder estimate may include a positive allowance
even when the local estimate on the workspace holds with `A = 0`.
-/

public section

namespace OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.CostBounds

open OAI.Analysis.Calculus.JetBounds

variable (p : CostBounds) [p.Ready]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {U : Set E} {R A : ℝ} {k : ℕ}

/-- Unit-radius bound when the background is controlled at the
construction radius. -/
theorem jetBoundOn_of_construction_remainder (hk : k ≤ 96)
    (h : JetBoundOn k 1 1 (f - g) U (R + A))
    (hg : JetBoundOn 96 2 (p.a 510)⁻¹ g U R) :
    JetBoundOn k 1 1 f U (p.a 511 * R + A) :=
  h.of_sub_of_gevrey_two_le_mul_add hg hk (by spend []) (by push_cast; spend [])

/-- Unit-radius bound when the background is controlled at the test
radius. -/
theorem jetBoundOn_of_test_remainder (hk : k ≤ 96)
    (h : JetBoundOn k 1 1 (f - g) U (R + A))
    (hg : JetBoundOn 96 2 p.S⁻¹ g U R) :
    JetBoundOn k 1 1 f U (p.a 701 * R + A) :=
  h.of_sub_of_gevrey_two_le_mul_add hg hk (by spend []) (by push_cast; spend [])

end OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.CostBounds
