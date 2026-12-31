module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowMonic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import Mathlib.Tactic.Linarith

/-!
# Depth score

The duration through which a cut specializes into a kernel.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
open scoped Ac
variable {R : Arith} {v : R.Place} (s : Specialization v)

def Scores (A B : R.Bundle) (f : Mor A.obj B.obj) (X : A.Cut) (d : ℝ) : Prop :=
  ∀ ⦃a b : ℝ⦄, a < b → b-a ≤ d → s.sp a b A X ≤ ((v.reduce a b).map f).ker

variable {s} {A B C : R.Bundle} {f : Mor A.obj B.obj} {g : Mor B.obj C.obj}
  {X X' : A.Cut} {Y : B.Cut} {d e : ℝ}

lemma Scores.smaller (h : s.Scores A B f X d) (l : e ≤ d) :
    s.Scores A B f X e :=
  fun _ _ p q => h p (q.trans l)

lemma scores_of_nonpos (l : d ≤ 0) :
    s.Scores A B f X d :=
  fun _ _ p q => (not_lt_of_ge (q.trans l) (sub_pos.mpr p)).elim

lemma Scores.atWindow (h : s.Scores A B f X d) {a b : ℝ}
    (q : b-a ≤ max d 0) : s.sp a b A X ≤ ((v.reduce a b).map f).ker := by
  rcases lt_or_ge a b with p|p
  · exact h p ((le_max_iff.mp q).resolve_right (sub_pos.mpr p).not_ge)
  rw [(v.reduce_isZero p B.obj).eq_to ((v.reduce a b).map f),Mor.ker_zero]
  exact le_top

variable [s.Good]

lemma Scores.sub (h : s.Scores A B f X d) (l : X' ≤ X) :
    s.Scores A B f X' d :=
  fun _ _ p q => (s.sp_mono _ _ A l).trans (h p q)

lemma scores_bot : s.Scores A B f ⊥ d := by
  intro a b _ _
  rw [sp_bot]; exact bot_le

lemma Scores.comp (h : s.Scores A B f X d)
    (k : s.Scores B C g Y e) (l : (A.map B f).push X ≤ Y) :
    s.Scores A C (f ≫ₐ g) X (d+e) := by
  intro a b p q
  let z := min b (a + max e 0)
  have lo : a ≤ z := le_min p.le (le_add_of_nonneg_right (le_max_right ..))
  have hi : z ≤ b := min_le_left ..
  rw [AF.map_seq,Mor.ker_seq,←Mor.push_le_iff]
  apply le_trans _ (show (v.slide a z a b B.obj).push (s.sp a z B Y) ≤ _ from ?_)
  · rw [s.slide_prefix_push_sp lo hi]
    refine le_inf (s.push_sp_le a b A B f l) ?_
    rw [ExactA.iff_range.mp (v.slide_exact lo hi _),
      Mor.push_le_iff, ←Mor.ker_seq, v.slide_nat,
      Mor.ker_seq, ←Mor.push_le_iff, s.slide_suffix_push_sp lo hi]
    apply h.atWindow
    dsimp only [z]
    rw [sub_le_comm,le_min_iff]
    constructor <;> linarith [le_max_left d 0,le_max_right d 0,le_max_left e 0]
  · rw [Mor.push_le_iff, ← Mor.ker_seq, ←v.slide_nat, Mor.ker_seq]
    apply (k.atWindow ((sub_le_iff_le_add'.mpr (min_le_right ..)))).trans
    rw [←Mor.pull_bot]
    exact Mor.pull_mono _ bot_le

lemma Scores.pre (k : s.Scores B C g Y e) (l : (A.map B f).push X ≤ Y) :
    s.Scores A C (f ≫ₐ g) X e := by
  simpa using (scores_of_nonpos le_rfl).comp k l

lemma Scores.post (C : R.Bundle) (g : Mor B.obj C.obj)
    (h : s.Scores A B f X d) : s.Scores A C (f ≫ₐ g) X d := by
  simpa using h.comp (C := C) (g := g) (scores_of_nonpos le_rfl) le_rfl

lemma Scores.image (h : s.Scores A C (f ≫ₐ g) X d)
    (m : ∀ a b, ((v.reduce a b).map f).Monic) :
    s.Scores B C g ((A.map B f).push X) d := by
  intro a b p q
  rw [←s.push_sp_monic a b A B (m _ _), Mor.push_le_iff, ←Mor.ker_seq, ←AF.map_seq]
  exact h p q

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
