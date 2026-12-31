module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TensorPure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic

/-!
# Reduction of saturated subobjects
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

namespace Place

variable (v : R.Place) (a b : ℝ)

theorem short_reduce {X Y Z : R.C} [IsBundle Z] {f : Mor X Y} {g : Mor Y Z}
    (h : ShortExactA f g) :
    ShortExactA ((v.reduce a b).map f) ((v.reduce a b).map g) :=
  short_wr h _

theorem monic_reduce_incl {A : R.C} (U : Sb A) (hu : IsBundle U.quot) :
    ((v.reduce a b).map U.incl).Monic :=
  (v.short_reduce a b U.short).monic

variable {A B : R.Bundle} {X : A.Cut} {Y : B.Cut}

theorem deg_spRat (hx : A.Rational X) :
    R.deg (v.spRat a b A X).obj = v.weight * width a b * R.rank X.obj := by
  rw [spRat, AF.sub, R.deg_range_of_monic (v.monic_reduce_incl _ _ _ hx.isSat.2),
    v.deg_reduce, ← A.rank_fiber, hx.fiber_sat]

theorem len_spRat (hx : A.Rational X) :
    v.len (v.spRat a b A X).obj = width a b * R.rank X.obj := by
  rw [len, deg_spRat v _ _ hx, mul_assoc, mul_div_cancel_left₀ _ v.weight_pos.ne']

theorem spRat_mono {X' : A.Cut} (hx : A.Rational X) (hx' : A.Rational X') (h : X ≤ X') :
    v.spRat a b A X ≤ v.spRat a b A X' :=
  (v.reduce a b).sub_mono ((hx.sat_le_sat hx').mpr h)

theorem push_spRat_le (hx : A.Rational X) (hy : B.Rational Y)
    (f : Mor A.obj B.obj) (h : (A.map B f).push X ≤ Y) :
    ((v.reduce a b).map f).push (v.spRat a b A X) ≤ v.spRat a b B Y := by
  rw [spRat, ← (v.reduce_rightExact a b).sub_push]
  apply (v.reduce a b).sub_mono
  rwa [hy.le_sat_iff, Bundle.fiber_push A B, hx.fiber_sat]

end Place

namespace Specialization

variable {v : R.Place} (s : Specialization v) [s.Good] (a b : ℝ) {A : R.Bundle} {X : A.Cut}

theorem sp_eq_spRat (hx : A.Rational X) :
    s.sp a b A X = v.spRat a b A X := by
  have h := s.push_sp_le a b hx.subbundle A (X := ⊤) (Y := X) (A.sat X).incl
    (by rw [hx.subbundle_map, Mor.push_top, Sb.range_incl])
  rw [sp_top, Mor.push_top] at h
  refine (eq_of_le_of_rk_ge (show v.spRat a b A X ≤ _ from h) ?_).symm
  change R.deg (s.sp a b A X).obj ≤ R.deg (v.spRat a b A X).obj
  rw [s.deg_sp, v.deg_spRat a b hx]

theorem sp_of_sat (hx : A.Rational X) :
    s.sp a b A X = (v.reduce a b).sub (A.sat X) :=
  s.sp_eq_spRat a b hx

end Specialization
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
