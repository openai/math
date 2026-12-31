module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPAFSpace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK.Q1HKExtra

/-!
# Weaker falloff for closed gluing

The right inverse interface uses the isotropic weaker weight −1/2.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AFWeight

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Global.HK

/-- Perturbations in the weak weight. -/
abbrev weakData (J : ℕ) : RawSpace (CData (X 3)) :=
  (space .l2 J (-1/2) (Mat 3)).prod (space .l2 (J-1) (-3/2) (Mat 3))

abbrev weakSource (J : ℕ) : RawSpace (X 3 → Y) :=
  space .l2 (J-2) (-5/2) Y

structure WeakRI (v : CData (X 3)) where
  sol : (X 3 → Y) →ₗ[ℝ] CData (X 3)
  bound (J : ℕ) (hj : 22 ≤ J) : ∃ C : ℝ, 0 < C ∧
    ∀ y, (weakSource J).Has y →
      (weakData J).Bd (C * (weakSource J).size y) (sol y)
  solves {J : ℕ} (hj : 22 ≤ J) {y} (hy : (weakSource J).Has y) :
    dphi 0 v (sol y) = y
  symmetric {J : ℕ} (hj : 22 ≤ J) {y} (hy : (weakSource J).Has y) (x) :
    ((sol y).1 x).Symm ∧ ((sol y).2 x).Symm

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AFWeight
