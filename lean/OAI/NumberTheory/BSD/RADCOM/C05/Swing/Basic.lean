module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Orchard
import OAI.NumberTheory.ShaFiniteness.Direct.Blocks

/-!
# Basic API for orchards

Ranks of lane pieces; grades and their telescoping. Static facts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard

open Energy Set

variable {B : Blocks} {v : Dims B} {O : Orchard v}

namespace Setup

variable (h : O.Setup)
include h

lemma piece_mono : Monotone O.piece := fun _ _ hST =>
  inf_eq_left.mp ((h.piece_inter _ _).symm.trans (congrArg _ (inter_eq_self_of_subset_left hST)))

/-- A valuation on lane pieces sums. -/
lemma piece_sum {A : Type*} [AddCommMonoid A] (m : O.Term → A) (c : O.Lane → A)
    (h0 : m ⊥ = 0)
    (hm : ∀ S T, m (O.piece S ⊓ O.piece T) + m (O.piece S ⊔ O.piece T) =
      m (O.piece S) + m (O.piece T))
    (hc : ∀ a, m (O.piece {a}) = c a) (s : Finset O.Lane) :
    m (O.piece s) = ∑ a ∈ s, c a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.coe_empty, h.piece_empty, h0, Finset.sum_empty]
  | @insert a s ha ih =>
      have hadd := hm {a} (s : Set O.Lane)
      have hdisj : {a} ∩ (s : Set O.Lane) = ∅ := by
        ext b
        simp +contextual [ha]
      rw [← h.piece_inter, hdisj, h.piece_empty, h0, zero_add, hc, ih] at hadd
      rw [Finset.coe_insert, ← singleton_union, h.piece_union, hadd, Finset.sum_insert ha]

end Setup

namespace Ranks

variable {m : O.Stage → O.Term → ℝ} {w : O.Lane → ℝ} (h : O.Ranks m w)
include h

lemma r_nonneg (i : O.Stage) (U : O.Term) : 0 ≤ m i U :=
  (h.r_bot i).symm.trans_le (h.r_mono i bot_le)

lemma r_piece_sum (hO : O.Setup) (i : O.Stage) (s : Finset O.Lane) :
    m i (O.piece s) = ∑ a ∈ s, w a :=
  hO.piece_sum _ _ (h.r_bot i) (fun _ _ => h.r_val i _ _) (h.r_piece i) _

lemma r_top_sum (hO : O.Setup) (i : O.Stage) : m i ⊤ = ∑ a, w a := by
  simpa only [Finset.coe_univ, hO.piece_univ] using h.r_piece_sum hO i Finset.univ

variable [LinearOrder O.Lane]

lemma grade_sum (hO : O.Setup) (i : O.Stage) (U : O.Term) :
    ∑ a, O.grade (m i) U a = m i U := by
  have := OAI.NumberTheory.ShaFiniteness.Blocks.sum_prefix_diff (fun S => m i (U ⊓ O.piece S))
  simpa only [grade, hO.piece_univ, hO.piece_empty, inf_top_eq, inf_bot_eq,
    h.r_bot, sub_zero] using this

lemma grade_nonneg (hO : O.Setup) (i : O.Stage) (U : O.Term) (a : O.Lane) :
    0 ≤ O.grade (m i) U a :=
  sub_nonneg_of_le (h.r_mono i (inf_le_inf le_rfl (hO.piece_mono Iio_subset_Iic_self)))

lemma grade_mono (hO : O.Setup) (i : O.Stage) {U V : O.Term} (huv : U ≤ V) (a : O.Lane) :
    O.grade (m i) U a ≤ O.grade (m i) V a := by
  let lo := O.piece (Iio a)
  let hi := O.piece (Iic a)
  have hle : lo ≤ hi := hO.piece_mono Iio_subset_Iic_self
  change m i (U ⊓ hi) - m i (U ⊓ lo) ≤ m i (V ⊓ hi) - m i (V ⊓ lo)
  suffices m i (U ⊓ hi) + m i (V ⊓ lo) ≤ m i (U ⊓ lo) + m i (V ⊓ hi) by linarith
  rw [← h.r_val]
  apply add_le_add
  · exact h.r_mono i (le_inf (le_trans inf_le_left inf_le_left) (le_trans inf_le_right inf_le_right))
  · exact h.r_mono i (sup_le (inf_le_inf huv le_rfl) (inf_le_inf le_rfl hle))

lemma grade_piece (hO : O.Setup) (i : O.Stage) (S : Set O.Lane) (a : O.Lane) :
    O.grade (m i) (O.piece S) a = S.indicator w a := by
  rw [grade, ← hO.piece_inter, ← hO.piece_inter]
  by_cases ha : a ∈ S
  · rw [indicator_of_mem ha]
    have hi : S ∩ Iic a = {a} ∪ (S ∩ Iio a) := by
      ext b
      rcases eq_or_ne b a with rfl | hba
      · simp [ha]
      · simp [le_iff_eq_or_lt, hba]
    rw [hi, hO.piece_union]
    have hdisj : {a} ∩ (S ∩ Iio a) = ∅ := by
      ext b
      simp +contextual
    have hval := h.r_val i (O.piece {a}) (O.piece (S ∩ Iio a))
    rw [← hO.piece_inter, hdisj, hO.piece_empty, h.r_bot, zero_add, h.r_piece] at hval
    exact sub_eq_iff_eq_add.mpr hval
  · rw [indicator_of_notMem ha]
    have hi : S ∩ Iic a = S ∩ Iio a := by
      ext b
      rcases eq_or_ne b a with rfl | hba
      · simp [ha]
      · simp [le_iff_eq_or_lt, hba]
    rw [hi, sub_self]

lemma grade_top (hO : O.Setup) (i : O.Stage) (a : O.Lane) :
    O.grade (m i) ⊤ a = w a := by
  simpa only [hO.piece_univ, indicator_univ] using h.grade_piece hO i univ a

lemma grade_le (hO : O.Setup) (i : O.Stage) (U : O.Term) (a : O.Lane) :
    O.grade (m i) U a ≤ w a :=
  (h.grade_mono hO i le_top a).trans_eq (h.grade_top hO i a)

end Ranks

namespace Basic

variable (h : O.Basic)
include h

lemma r_top (i : O.Stage) : O.r i ⊤ = 1 :=
  (h.r_top_sum h.toSetup i).trans h.weight_sum

lemma r_le (i : O.Stage) (U : O.Term) : O.r i U ≤ 1 :=
  (h.r_mono i le_top).trans_eq (h.r_top i)

lemma d_piece_sum (i : O.Stage) (s : Finset O.Lane) :
    O.d i (O.piece s) = ∑ a ∈ s, O.w a • O.g a :=
  h.piece_sum _ _ (h.d_bot i)
    (fun S T => h.d_val (h.fresh_piece i S) (h.fresh_piece i T)) (h.d_piece i) _

lemma d_top (i : O.Stage) : O.d i ⊤ = ∑ a, O.w a • O.g a := by
  simpa only [Finset.coe_univ, h.piece_univ] using h.d_piece_sum i Finset.univ

end Basic
end OAI.NumberTheory.BSD.RADCOM.Orchard
