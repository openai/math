module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Para
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFocusJob
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Long wave propagation near the cusp (§L1(4))

For the M6 argument. Classical solutions supported in a deep region
of the wedge, width increasing exponentially to a small fixed cutoff.
The slab can be logarithmically long. We only need homogeneous propagation
at level one.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

open scoped Accelerate

open ER Wedge Wave Set

/-- Energy bound for supported waves. -/
def Long (K : Scale) (D : Drum) (d : ℝ → Set (X 3))
    (a : ℋ (LinearEq IdS)) : Prop :=
  ∃ w : ℝ, 0 < w ∧ ∀ M : ℝ,
    ∃ C : ℋ ℝ, K.Modt C ∧
      Ev (∀ s t : ℝ, s ≤ t → t ≤ s + M * Real.log K.val →
        ∀ u : X 4 → Ten ℂ, COn 2 u (region d (Icc s t)) →
          (∀ x ∈ region d (Icc s t), residual a u x = 0) →
          (∀ x ∈ region d (Icc s t), u x ≠ 0 →
            x ∈ D.strip ∧ D.ρ x ≤ w * depth D.b t (x 0)) →
          eSq d t u ≤ C * eSq d s u)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
