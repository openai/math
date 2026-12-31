module

public import OAI.NumberTheory.Langlands.CAT0Defs
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # Half squared costs -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

/-- Half squared distance. -/
def halfDist {X : Type*} [PseudoMetricSpace X] (x y : X) : ℝ :=
  dist x y ^ 2 / 2

variable {X : Type*} [PseudoMetricSpace X]

theorem halfDist_nonneg (x y : X) : 0 ≤ halfDist x y := by
  unfold halfDist
  positivity

theorem halfDist_comm (x y : X) : halfDist x y = halfDist y x := by
  unfold halfDist
  rw [dist_comm]

@[simp] theorem halfDist_self (x : X) : halfDist x x = 0 := by simp [halfDist]

section
variable [CAT0 X]

theorem halfDist_quad (x y z w : X) :
    halfDist x w + halfDist y z - halfDist x z - halfDist y w ≤ dist x y * dist z w := by
  unfold halfDist
  linear_combination CAT0.quadrilateral x y z w / 2

theorem halfDist_diag (x y z w : X) :
    halfDist x z + halfDist y w ≤
      halfDist x y + halfDist y z + halfDist w z + halfDist x w := by
  unfold halfDist
  rw [dist_comm w z, dist_comm x w]
  linear_combination CAT0.squared_diagonals x y z w / 2

end
end OAI.NumberTheory.Langlands.BlochKato.SR
