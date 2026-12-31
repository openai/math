module

public import OAI.Analysis.Calculus.JetBounds.Taylor

/-!
# Second order errors from jets

A chord defect estimate from two Taylor estimates at the same base;
keeps the chord fraction as a factor.
-/

open scoped OAI.Analysis.NormEstimates

public section

open Set
open scoped OAI.Analysis.NormEstimates.FastNormed

namespace OAI.Analysis.Calculus.JetBounds.JetBoundOn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {s : Set E} {f : E → F} {A : ℝ} {x y : E}

theorem linear_error (h : JetBoundOn 2 1 1 f s A) (hs : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ A * ‖y - x‖ ^ 2 := by
  have seg := hs.segment_subset hx (show x + (y - x) ∈ s by rwa [add_sub_cancel])
  simpa [taylorApprox_one, sub_sub] using (h.subset seg).taylor_le one_pos

theorem chord_error (h : JetBoundOn 2 1 1 f s A) (hs : Convex ℝ s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ s) (hy : y ∈ s) :
    ‖f (x + t • (y - x)) - f x - t • (f y - f x)‖ ≤ 2 * A * t * ‖y - x‖ ^ 2 := by
  have hz : x + t • (y - x) ∈ s :=
    hs.segment_subset hx hy (by rw [segment_eq_image']; exact ⟨t, ht, rfl⟩)
  have ha := (h _ hx).nonneg
  have z := h.linear_error hs hx hz
  rw [add_sub_cancel_left, map_smul, norm_smul_of_nonneg ht.1, mul_pow] at z
  rw [← sub_sub_sub_cancel_right _ _ (t • fderiv ℝ f x (y - x)), ← smul_sub]
  refine (_root_.norm_sub_le ..).trans ?_
  rw [norm_smul_of_nonneg ht.1]
  refine (add_le_add z (mul_le_mul_of_nonneg_left (h.linear_error hs hx hy) ht.1)).trans ?_
  calc
    _ ≤ A * (t * ‖y - x‖ ^ 2) + t * (A * ‖y - x‖ ^ 2) := by
      gcongr
      rw [sq]
      exact mul_le_of_le_one_right ht.1 ht.2
    _ = _ := by ring

end OAI.Analysis.Calculus.JetBounds.JetBoundOn
