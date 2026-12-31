module

public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Pair
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Tactic.Module

/-!
# Shape and merger
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

namespace Tray

open NumberTheory.Langlands

open Slot

variable {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C] {S : LMS C} {E : Type} [NormedAddCommGroup E]
variable {n m : ℕ} {Y : Finset E} {δ : ℝ} {G : Gates (4^n)}
variable {B : Table S n m Y δ G} (T : Tray B)
variable {k l : ℕ}

variable {y z : E}

theorem radius (h : k ≤ m) (hy : y ∈ Y) :
    |dist (T.x k y) (S.rep _ T.base) ^ 2 - k * ‖y‖ ^ 2| ≤ δ := by
  have hc : B.plays (fun _ => none) (pad S (weave (block h)) (S.rep _ T.base)) := by
    rw [pad_rep]; exact T.center
  have H := B.space (T.play h hy (block h)) hc
  rw [dist_pad, ← (block h).sum_comp,Fintype.sum_sum_type] at H
  simpa using H

theorem horiz (h : k ≤ m) (hy : y ∈ Y) (hz : z ∈ Y) :
    |dist (T.x k y) (T.x k z) ^ 2 - k * ‖y - z‖ ^ 2| ≤ δ := by
  have H := B.space (T.play h hy (block h)) (T.play h hz (block h))
  rw [dist_pad, ← (block h).sum_comp,Fintype.sum_sum_type] at H
  simpa using H

theorem disjoint (h : k+l ≤ m) (hy : y ∈ Y) (hz : z ∈ Y) :
    |dist (T.cloud.left k l y) (T.cloud.right k l z) ^ 2 -
        (k * ‖y‖ ^ 2 + l * ‖z‖ ^ 2)| ≤ δ := by
  have H := B.space (T.left (pairBlock h) h hy) (T.right (pairBlock h) h hz)
  rw [distance, (pairBlock h).partition] at H
  simpa using H


theorem merge [NormedSpace ℝ E] (h : k+l ≤ m) (hy : y ∈ Y)
    (hhalf : (1/2 : ℝ) • y ∈ Y) :
    dist (T.cloud.both k l ((1/2 : ℝ) • y))
      (interp (T.cloud.left k l y) (T.cloud.right k l y) (1/2)) ^ 2 ≤ 5/4 * δ := by
  let D := pairBlock h
  let a := (1/2 : ℝ) • y
  have hb := T.both D h (show a ∈ Y from hhalf)
  have ha : y - a = a := by unfold a; module
  have hn : ‖a‖ = ‖y‖ / 2 := by
    unfold a; rw [norm_smul]; norm_num; ring
  have hl := B.space (T.left D h hy) hb
  have hr := B.space (T.right D h hy) hb
  rw [distance, D.partition] at hl hr
  simp [ha,hn] at hl hr
  rw [dist_comm]
  refine (dist_interp_sq_le _ _ _ (by norm_num) (by norm_num)).trans ?_
  linear_combination (abs_le.mp hl).2 / 2 + (abs_le.mp hr).2 / 2 +
    (abs_le.mp (T.disjoint h hy hy)).1 / 4

end Tray
end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
