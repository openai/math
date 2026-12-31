module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lower
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.AFExact

/-! Sharp depths as inclusions of ranges. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {X Y : R.C} (v : R.Place) {a b d : ℝ}

lemma capturesLoss_iff_range [IsBundle X] [IsBundle Y] {f : Mor X Y}
    (h : (R.η.map f).IsIso) (hd : 0 ≤ d) :
    v.CapturesLoss f d ↔ (v.lower (-d) Y).range ≤ f.range := by
  rw [v.capturesLoss_iff h hd, ← v.lower_eq_zero hd]
  conv_rhs => rw [← f.range.ker_proj]
  rw [Mor.range_le_ker_iff, ← lower_nat,
    ← Mor.seq_zero ((v.shift (-d)).map f.range.proj),
    ((v.shift_exact _).map_epic f.range.proj_epic).cancel]

lemma reduce_zero_iff_range (f : Mor X Y) (le : a ≤ b) :
    (v.reduce a b).map f = 0 ↔ f.range ≤ (v.lower (a - b) Y).range := by
  let g := v.lower (a - b) Y
  have eg : ((v.shift b).map g).range = (v.trans a b Y).range := by
    unfold g
    rw [ v.shift_lower (sub_add_cancel a b) (sub_nonpos.mpr le),
      Mor.range_seq, (IsoA.hom_epic _).range, Mor.push_top]
  change _ ↔ _ ≤ g.range
  conv_rhs => rw [← g.range.ker_proj, Mor.range_le_ker_iff,
    ← (v.shift_faithful b).map_eq_zero, AF.map_seq, ← Mor.range_le_ker_iff,
    ← ((v.shift_exact b).map_exact g.exact_range).range, eg, (v.proj_exact le Y).range,
    Mor.range_le_ker_iff, v.proj_nat]
  rw [← (v.proj_epic a b X).cancel, Mor.seq_zero]

lemma vanishesTo_iff_range (f : Mor X Y) (hd : 0 ≤ d) :
    v.VanishesTo f d ↔ f.range ≤ (v.lower (-d) Y).range := by
  constructor
  · intro h
    rw [← zero_sub]
    exact (v.reduce_zero_iff_range f hd).mp (h hd (by simp))
  intro h a b le hd'
  rw [v.reduce_zero_iff_range f le]
  refine h.trans ?_
  rw [← v.trans_lower (show -d ≤ a - b by rw [← neg_sub b a]; exact neg_le_neg hd')
      (sub_nonpos.mpr le), Mor.range_seq]
  exact Mor.push_le_range ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
