module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Zone
import Mathlib.Tactic.Linarith

/-!
# Slot splitting
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script Extra MPoly Grid

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A (Option μ))}
  (F : Frame g 1)

def clipL (b : ℝ) (I : ℝ × ℝ) := (min b I.1, I.2)
def clipR (b : ℝ) (I : ℝ × ℝ) := (I.1, min (-b) I.2)

lemma clipL_le (b I) : clipL b I ≤ I := ⟨min_le_right .., le_rfl⟩
lemma clipR_le (b I) : clipR b I ≤ I := ⟨le_rfl, min_le_right ..⟩

lemma clipL_has (b I) : (fore b).has (clipL b I) := in_fore (min_le_left ..)
lemma clipR_has (b I) : (back b).has (clipR b I) := in_back (min_le_left ..)

lemma extent_clip (b I) : extent (clipL b I) + extent (clipR b I) = extent I := by
  simp only [extent, clipL, clipR]
  grind

lemma extent_inf {b I J} (h : (fore b).has I) (k : (back b).has J) :
    extent (I ⊓ J) = 0 := by
  obtain ⟨_, hi⟩ := h
  obtain ⟨_, hj⟩ := k
  exact extent_zero ((add_le_add ((inf_le_left).trans hi).1 ((inf_le_right).trans hj).2).trans
    (add_neg_cancel b).le)

namespace Frame

variable [Finite μ]

lemma fore_back (b t) : Disjoint (F.region (fore b) t) (F.region (back b) t) := by
  apply region_disjoint
  intro p i q j
  rw [F.slot_inf]
  apply (Slice.eq_of_rank_le bot_le ?_).ge
  rw [F.slot_rank, extent_inf (in_fore le_rfl) (in_back le_rfl), zero_mul, Slice.rank_bot]

lemma slot_split (b t p I) :
    F.slot t p I = F.slot t p (clipL b I) ⊔ F.slot t p (clipR b I) := by
  refine (Slice.eq_of_rank_le (sup_le (F.slot_mono t le_rfl (clipL_le ..))
    (F.slot_mono t le_rfl (clipR_le ..))) ?_).symm
  have k := Slice.modular (F.slot t p (clipL b I)) (F.slot t p (clipR b I))
  rw [F.slot_inf, F.slot_rank, F.slot_rank, F.slot_rank,
    extent_inf (clipL_has ..) (clipR_has ..), zero_mul, ← add_mul, extent_clip] at k
  rw [F.slot_rank]; linarith only [k]

lemma slot_split_cut (b t p I e) :
    F.rect.cut e (F.slot t p I) =
    F.rect.cut e (F.slot t p (clipL b I)) ⊔ F.rect.cut e (F.slot t p (clipR b I)) := by
  rw [F.slot_split b]; apply F.rect.cut_sup
  rw [← F.slot_split, F.slot_defect, F.slot_defect, F.slot_defect, ← add_mul, extent_clip]

lemma slot_cover {I J K : ℝ × ℝ} (b) (h : clipL b I ≤ J) (k : clipR b I ≤ K) (t p) :
    F.slot t p I ≤ F.slot t p J ⊔ F.slot t p K := by
  rw [F.slot_split b]
  exact sup_le_sup (F.slot_mono _ le_rfl h) (F.slot_mono _ le_rfl k)

end Frame
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
