module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpRange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AFBasic

/-! # Coverage through finite windows -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {X Y : R.C} {v : R.Place} {f : Mor X Y} {a b c d : ℝ}

theorem CapturesLoss.exists_tail [IsBundle X] [IsBundle Y]
    (cap : v.CapturesLoss f d) (iso : (R.η.map f).IsIso) (hd : 0 ≤ d) :
    ∃ β : Mor Y (v.shift d X),
      f ≫ₐ β = v.raise d X ∧ β ≫ₐ (v.shift d).map f = v.raise d Y := by
  have mono := (v.shift_exact d).map_monic ((R.η_monic_iff f).mp iso.monic)
  have ex := (v.shift_exact d).map_exact f.exact_range
  have z : v.raise d Y ≫ₐ (v.shift d).map f.range.proj = 0 := by
    rw [← raise_nat, (v.raise_eq_zero hd).mpr ((v.capturesLoss_iff iso hd).mp cap),
        Mor.seq_zero]
  obtain ⟨β,eq⟩ := mono.exists_lift (v.raise d Y) (by rw [ex.range, Mor.range_le_ker_iff]; exact z)
  refine ⟨β,mono.cancel.mp ?_,eq⟩
  rw [Mor.seq_assoc, eq, raise_nat]

/-- Window image of the lower range is the prefix (written
without slide). -/
theorem reduce_sub_lower (v : R.Place) (a b d : ℝ) (hd : 0 ≤ d) (X : R.C) :
    (v.reduce a b).sub (v.lower (-d) X).range =
      (v.trans (b-d) b X ≫ₐ v.proj a b X).range := by
  rw [(v.reduce_rightExact a b).sub_range, ← (v.proj_epic a b _).range_seq, ← proj_nat,
    v.shift_lower (show -d + b = b-d from add_comm ..) (neg_nonpos.mpr hd), Mor.seq_assoc,
    (IsoA.hom_epic _).range_seq]

theorem CapturesLoss.prefix_le [IsBundle X] [IsBundle Y]
    (cap : v.CapturesLoss f d) (iso : (R.η.map f).IsIso) (hd : 0 ≤ d) (a b : ℝ) :
    (v.trans (b-d) b Y ≫ₐ v.proj a b Y).range ≤ ((v.reduce a b).map f).range := by
  rw [← v.reduce_sub_lower a b d hd, ← (v.reduce_rightExact a b).sub_range]
  exact (v.reduce a b).sub_mono ((v.capturesLoss_iff_range iso hd).mp cap)

variable (v)

theorem range_raise_eq_lower (hd : 0 ≤ d) (X : R.C) :
    (v.raise d X).range = (v.lower (-d) (v.shift d X)).range := by
  rw [raise, lower_shift v (add_neg_cancel d) (neg_nonpos.mpr hd),
    (IsoA.inv_epic _).range_seq, (IsoA.hom_epic _).range_seq]

theorem range_reduce_raise (hd : 0 ≤ d) (a b : ℝ) (X : R.C) :
    ((v.reduce a b).map (v.raise d X)).range =
      (v.trans (b-d) b (v.shift d X) ≫ₐ v.proj a b (v.shift d X)).range := by
  rw [← (v.reduce_rightExact a b).sub_range, v.range_raise_eq_lower hd, v.reduce_sub_lower a b d hd]

theorem ker_reduce_raise (hd : 0 ≤ d) (le : a + d ≤ b) (X : R.C) [IsBundle X] :
    ((v.reduce a b).map (v.raise d X)).ker =
      (v.trans (a+d) b X ≫ₐ v.proj a b X).range := by
  have hd' := neg_nonpos.mpr hd
  have le' := le_add_of_nonneg_right (a := a) hd
  have mono : (v.raise d X).Monic :=
    (IsoA.inv_monic _).seq (v.trans_monic hd X)
  have sq : ((v.shift b).map (v.raise d X)).push (v.trans (a+d) b X).range =
      (v.trans a b (v.shift d X)).range := by
    rw [← Mor.range_seq, ← trans_nat, Mor.range_seq, ← (v.shift_exact _).sub_range,
      v.range_raise_eq_lower hd, (v.shift_exact _).sub_range,
      v.shift_lower (by rw [add_comm a, neg_add_cancel_left] : -d + (a+d) = a) hd',
      (IsoA.hom_epic _).range_seq, ← Mor.range_seq, trans_seq_trans v le' le]
  refine ((v.proj_epic a b X).push_pull _).symm.trans ?_
  rw [← Mor.ker_seq, ← proj_nat, Mor.ker_seq,
    ← (v.proj_exact (le'.trans le) _).range, ← sq,
    ((v.shift_exact b).map_monic mono).pull_push, ← Mor.range_seq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
