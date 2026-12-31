module

public import OAI.NumberTheory.Langlands.ED.Mix.GrStop
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.Combinatorics.Langlands.GapSup

/-! # Edge geometry -/

public section

namespace OAI.NumberTheory.Langlands.ED.Mix

open CategoryTheory.Langlands Combinatorics.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] [Abel C] {X S P Y : C}

  [Measured C] [TensorMeasured C]

local notation "w" => len C

private theorem convey (Y : C) {x y : Sb (X ⊗ₒ S)} {e : ℝ} (h : dist x y ≤ e) :
    dist (coat Y x) (coat Y y) ≤ w Y * e := by
  refine (Mor.dist_push_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left h ((w).nonneg Y)))
  rw [Sb.dist_eq, Sb.dist_eq]
  exact le_of_eq ((tRight_scales Y).sbDist_mul ..)

omit [Tensor C] [TensorMeasured C] in
private theorem bind {x y : Sb X} {e : ℝ} (h : dist x y ≤ e) :
    gap x y ≤ e :=
  (gap_le_rdist ..).trans ((dist_eq_rdist ..).symm.trans_le h)

theorem sandwich {p q : Sb S} (h : p ≤ q)
    {x : Sb X} {a : Sb (X ⊗ₒ P)} {b : Sb (P ⊗ₒ Y)}
    {u : Sb (X ⊗ₒ S)} {v : Sb ((X ⊗ₒ P) ⊗ₒ S)}
    (fits : train P Y u ≤ stop u v b) {e : ℝ}
    (dx : dist (pane p q u) (pane p q (veil S x)) ≤ e)
    (da : dist (pane p q v) (pane p q (veil S a)) ≤ e) :
    gap (pane p q (veil S (fringe x P Y))) (pane p q (stop u v b)) +
      gap (pane p q (stop u v b)) (pane p q (veil S (crosscut x a b))) ≤
      (w Y + 2 * w Y * w P) * e := by
  rw [show (w Y + 2 * w Y * w P) * e =
    w Y * (w P * e) + (w Y * e + (w Y * (w P * e) + 0)) by ring]
  refine add_le_add ?_ ?_
  · rw [← train_veil, pane_train]
    have lo : train P Y (pane p q u) ≤ pane p q (stop u v b) := by
      rw [← pane_train]
      exact grCut_mono le_rfl le_rfl fits
    exact (gap_anti_right lo _).trans
      (bind (convey Y (convey P ((dist_comm ..).trans_le dx))))
  · refine (gap_mono_left (pane_stop ..) _).trans ((gap_anti_right (pane_point h ..) _).trans ?_)
    exact (gap_inf₂ ..).trans (add_le_add (bind (convey Y da))
      ((gap_sup₂ ..).trans (add_le_add (bind (convey Y (convey P dx))) (by simp))))

end OAI.NumberTheory.Langlands.ED.Mix
