module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Conormal jet norms

Pointwise jet norms measured in coordinates adapted to `x`, treating
`x ∂_x` (not `∂_x`) as one derivative. Used in the statements and when
taking limits. All evaluations are in `0 < x` (not traces) and only
used through orders to which the fields are differentiable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Filter Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def recenter (z : V 4) (v : ℝ × ℝ × V 3) : V 4 :=
  polar (z 0 + v.1) (x z * (1 + v.2.1)) (dir (ang z + v.2.2))

def bnorm (k : ℕ) (f : V 4 → E) (z : V 4) : ℝ :=
  jnorm k (f ∘ recenter z) 0

/-- Conormal jet norms with two extra slots: full first derivatives,
and weighted second derivatives. -/
def bnorm2 (k : ℕ) (α : ℝ) (f : V 4 → E) (z : V 4) : ℝ :=
  max (bnorm k f z) (max (bnorm k (fderiv ℝ f) z)
    ((x z) ^ α * bnorm k (fderiv ℝ (fderiv ℝ f)) z))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
