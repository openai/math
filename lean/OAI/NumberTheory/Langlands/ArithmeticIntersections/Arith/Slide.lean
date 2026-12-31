module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Sliding windows and exact sequences
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {a b c d e f : ℝ}

namespace Place

variable (v : R.Place)

theorem windowProj_slide (h : a ≤ c) (k : b ≤ d) :
    v.windowProj a b ≫ₐ v.windowSlide a b c d =
      v.step b d ≫ₐ v.windowProj c d := by
  rcases le_total d c with r|r
  · exact ((v.window_isZero r).eq_to _).trans ((v.window_isZero r).eq_to _).symm
  have hc := v.windowProj_short r
  rcases le_total b a with s|s
  · rw [(v.window_isZero s).eq_to (v.windowProj ..), Mor.zero_seq,
      ← v.step_seq_step (s.trans h) r, Mor.seq_assoc, hc.exact.seq_eq_zero, Mor.seq_zero]
  have he : (v.windowProj a b).ker ≤ (v.step b d ≫ₐ v.windowProj c d).ker := by
    rw [← ExactA.iff_range.mp (v.windowProj_short s).exact,
      Mor.range_le_ker_iff, ← Mor.seq_assoc, v.step_seq_step s k,
      ← v.step_seq_step h r, Mor.seq_assoc, hc.exact.seq_eq_zero, Mor.seq_zero]
  have ex := (v.windowProj_epic a b).exists_desc _ he
  rw [windowSlide, ite_eq_left (And.intro h k), dite_eq_left ex]
  exact ex.choose_spec

theorem proj_slide (h : a ≤ c) (k : b ≤ d) (X : R.C) :
    v.proj a b X ≫ₐ v.slide a b c d X = v.trans b d X ≫ₐ v.proj c d X := by
  rw [proj, slide, trans, proj, ← wl_seq, ← wl_seq, windowProj_slide _ h k]

theorem slide_nat (a b c d : ℝ) {X Y : R.C} (f : Mor X Y) :
    (v.reduce a b).map f ≫ₐ v.slide a b c d Y =
      v.slide a b c d X ≫ₐ (v.reduce c d).map f :=
  (wr_seq_wl f _).trans (wl_seq_wr f _).symm

theorem slide_seq_slide (hac : a ≤ c) (hbd : b ≤ d) (hce : c ≤ e) (hdf : d ≤ f) (X : R.C) :
    v.slide a b c d X ≫ₐ v.slide c d e f X = v.slide a b e f X := by
  apply (v.proj_epic a b X).cancel.mp
  rw [← Mor.seq_assoc, proj_slide _ hac hbd, Mor.seq_assoc, proj_slide _ hce hdf,
    ← Mor.seq_assoc, trans_seq_trans _ hbd hdf, proj_slide _ (hac.trans hce) (hbd.trans hdf)]

@[simp] theorem slide_self (a b : ℝ) (X : R.C) : v.slide a b a b X = aid _ := by
  apply (v.proj_epic a b X).cancel.mp
  rw [proj_slide _ le_rfl le_rfl, trans_self, Mor.aid_seq, Mor.seq_aid]

theorem proj_slide_suffix (h : a ≤ b) (c : ℝ) (X : R.C) :
    v.proj a c X ≫ₐ v.slide a c b c X = v.proj b c X := by
  rw [proj_slide _ h le_rfl, trans_self, Mor.aid_seq]

theorem slide_suffix_epic (h : a ≤ b) (c : ℝ) (X : R.C) : (v.slide a c b c X).Epic := by
  rw [Mor.epic_iff_range]
  exact top_unique ((v.proj_epic b c X).range.ge.trans (by
    rw [← v.proj_slide_suffix h]; exact Mor.range_seq_le ..))

theorem slide_exact (h : a ≤ b) (k : b ≤ c) (X : R.C) :
    ExactA (v.slide a b a c X) (v.slide a c b c X) := by
  rw [ExactA.iff_range, ← (v.proj_epic a b X).range_seq,
    v.proj_slide le_rfl k, Mor.range_seq, ExactA.iff_range.mp (v.proj_exact k X),
    ← v.proj_slide_suffix h, Mor.ker_seq, (v.proj_epic a c X).push_pull]

theorem slide_prefix_monic (h : a ≤ b) (k : b ≤ c) (X : R.C) [IsBundle X] :
    (v.slide a b a c X).Monic := by
  rw [Mor.monic_iff_ker, ← (v.proj_epic a b X).push_pull ((v.slide a b a c X).ker),
    ← Mor.ker_seq, proj_slide _ le_rfl k, Mor.ker_seq,
    ← ExactA.iff_range.mp (v.proj_exact (h.trans k) X), ← v.trans_seq_trans h k, Mor.range_seq,
    (v.trans_monic k X).pull_push, ExactA.iff_range.mp (v.proj_exact h X), Mor.push_ker]

theorem slide_short (h : a ≤ b) (k : b ≤ c) (X : R.C) [IsBundle X] :
    ShortExactA (v.slide a b a c X) (v.slide a c b c X) :=
  ⟨v.slide_prefix_monic h k X, v.slide_exact h k X, v.slide_suffix_epic h c X⟩

theorem slide_zero (h : a ≤ c) (k : b ≤ d) (r : b ≤ c) (X : R.C) :
    v.slide a b c d X = 0 := by
  rw [← v.slide_seq_slide h le_rfl le_rfl k, (v.reduce_isZero r X).eq_to (v.slide a b c b X),
    Mor.zero_seq]

end Place

namespace Specialization

variable {v : R.Place} (s : Specialization v) [s.Good]

theorem slide_prefix_pull_sp (h : a ≤ b) (k : b ≤ c) (A : R.Bundle) (X : A.Cut) :
    (v.slide a b a c A.obj).pull (s.sp a c A X) = s.sp a b A X := by
  suffices (v.proj a b A.obj).pull ((v.slide a b a c A.obj).pull (s.sp a c A X)) =
      (v.proj a b A.obj).pull (s.sp a b A X) by
    simpa only [(v.proj_epic a b _).push_pull] using congrArg (v.proj a b A.obj).push this
  rw [← Mor.seq_pull, v.proj_slide le_rfl k, Mor.seq_pull]
  exact Good.pull_star' h k A X

theorem slide_suffix_push_sp (h : a ≤ b) (k : b ≤ c) (A : R.Bundle) (X : A.Cut) :
    (v.slide a c b c A.obj).push (s.sp a c A X) = s.sp b c A X := by
  rw [← (v.proj_epic a c A.obj).push_pull (s.sp a c A X), ← Mor.seq_push,
    v.proj_slide_suffix h]
  have t := Good.star_sup_range' (s := s) h k A X
  unfold star at t
  rw [← (v.proj_epic b c A.obj).push_pull (s.sp b c A X), ← t,
    Mor.push_sup, ← Mor.range_seq, v.trans_proj, Mor.range_zero, sup_bot_eq]

theorem slide_prefix_push_sp (h : a ≤ b) (k : b ≤ c) (A : R.Bundle) (X : A.Cut) :
    (v.slide a b a c A.obj).push (s.sp a b A X) =
      s.sp a c A X ⊓ (v.slide a b a c A.obj).range := by
  rw [← s.slide_prefix_pull_sp h k, Mor.push_pull]

theorem slide_push_sp (h : a ≤ c) (k : b ≤ d) (A : R.Bundle) (X : A.Cut) :
    (v.slide a b c d A.obj).push (s.sp a b A X) =
      s.sp c d A X ⊓ (v.slide a b c d A.obj).range := by
  rcases le_total c b with r | r
  · rw [← v.slide_seq_slide h le_rfl le_rfl k, (v.slide_suffix_epic h b _).range_seq,
      Mor.seq_push, s.slide_suffix_push_sp h r, s.slide_prefix_push_sp r k]
  rw [v.slide_zero h k r, Mor.zero_push, Mor.range_zero, inf_bot_eq]

theorem slide_pull_sp (h : a ≤ c) (k : b ≤ d) (A : R.Bundle) (X : A.Cut) :
    (v.slide a b c d A.obj).pull (s.sp c d A X) =
      s.sp a b A X ⊔ (v.slide a b c d A.obj).ker := by
  rw [← Mor.pull_push, s.slide_push_sp h k, Mor.pull_inf, Mor.pull_range, inf_top_eq]

end Specialization
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
