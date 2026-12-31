module

public import OAI.NumberTheory.Langlands.HorizontalCategory
public import OAI.NumberTheory.Langlands.EN.ULScale.Scale

/-!
# Step arithmetic
-/

public section

namespace OAI.NumberTheory.Langlands.Arrows.Scene.Windows

variable {a b t : ℝ}

theorem Step.mul_right (q : Step a b t) {c : ℝ} (hc : 0 ≤ c) :
    Step (a * c) (b * c) (t * c) := by
  have hm (x : ℝ) : max 0 (x * c) = max 0 x * c := by
    rw [max_mul_of_nonneg _ _ hc, zero_mul]
  refine ⟨mul_nonneg q.nonneg hc, ?_⟩
  rw [hm, hm, ← add_mul]
  exact mul_le_mul_of_nonneg_right q.le hc

theorem Step.scale {I : Type} (q : Step a b t) (s : EN.ULScale I) (i : I) :
    Step (a * s.T i) (b * s.T i) (t * s.T i) :=
  q.mul_right (s.T_pos i).le

end OAI.NumberTheory.Langlands.Arrows.Scene.Windows
