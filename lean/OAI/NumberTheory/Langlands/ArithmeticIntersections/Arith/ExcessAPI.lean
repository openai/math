module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Exchange
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Excess on reduction (P1 `amb:excess`, `amb:loss`)

API. The class `R.Excess` has no extra regularity assumptions.
Defect object for two cuts and an integral arrow. Formulas in terms of real degrees,
for rational cuts only.

* `Excess.deg_defect` : defect has degree the degree surplus.
* `Excess.excessMap_eq_len`: (with `excessMap_eq`) both excess lengths are the length of
  the reduction of the defect.
* `sum_weight_mul_excessMap_le`: the excess length sum estimate.
* `sum_weight_mul_excess_le` for the common case of two cuts in the same bundle.

For arbitrary specializations satisfying `Good`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac
variable {R : Arith}

namespace Bundle
variable (A B : R.Bundle)

/-- Defect: quotient of the saturation at `f X + Y` by the sum of
the image by `f` of the saturation at `X` and the saturation at `Y`. -/
def defect (f : Mor A.obj B.obj) (X : A.Cut) (Y : B.Cut) : R.C :=
  ((B.sat ((A.map B f).push X ⊔ Y)).incl.pull (f.push (A.sat X) ⊔ B.sat Y)).quot

end Bundle

namespace Specialization
variable {v : Place R} (s : Specialization v)
variable (a b : ℝ) (A B : R.Bundle)

/-- The intersection excess length. -/
def excess (X Y : A.Cut) : ℝ :=
  v.len (s.sp a b A X ⊓ s.sp a b A Y).obj - width a b * R.rank (X ⊓ Y).obj

/-- The preimage excess length across an integral arrow. -/
def excessMap (f : Mor A.obj B.obj) (X : A.Cut) (Y : B.Cut) : ℝ :=
  v.len (s.sp a b A X ⊓ ((v.reduce a b).map f).pull (s.sp a b B Y)).obj -
    width a b * R.rank (X ⊓ (A.map B f).pull Y).obj

end Specialization

class Excess (R : Arith) : Prop where
  defect_torsion {A B : R.Bundle} (f : Mor A.obj B.obj)
    {X : A.Cut} {Y : B.Cut} (hx : A.Rational X) (hy : B.Rational Y) :
    IsTorsion (A.defect B f X Y)
  deg_defect {A B : R.Bundle} (f : Mor A.obj B.obj)
    {X : A.Cut} {Y : B.Cut} (hx : A.Rational X) (hy : B.Rational Y) :
    R.deg (A.defect B f X Y) =
    (B.d ((A.map B f).push X ⊔ Y)).toReal + (A.d (X ⊓ (A.map B f).pull Y)).toReal -
      (A.d X).toReal - (B.d Y).toReal
  excessMap_eq_len {v : Place R} (s : Specialization v) [s.Good] (a b : ℝ)
    {A B : R.Bundle} (f : Mor A.obj B.obj) {X : A.Cut} {Y : B.Cut}
    (hx : A.Rational X) (hy : B.Rational Y) :
    s.excessMap a b A B f X Y = v.len (v.reduce a b (A.defect B f X Y))

namespace Specialization

export Excess (excessMap_eq_len)

@[simp] theorem excessMap_aid {v : Place R} (s : Specialization v) (a b : ℝ)
    (A : R.Bundle) (X Y : A.Cut) :
    s.excessMap a b A A (aid _) X Y = s.excess a b A X Y := by
  simp [excessMap, excess]

end Specialization

section

variable [Excess R] {ι : Type*} {v : ι → Place R}

theorem sum_weight_mul_excessMap_le
    (h : Pairwise (fun i j => (v i).Coprime (v j)))
    (s : ∀ i, Specialization (v i)) [∀ i, (s i).Good]
    (t : Finset ι) (a b : ι → ℝ) {A B : R.Bundle}
    (f : Mor A.obj B.obj) {X : A.Cut} {Y : B.Cut}
    (hx : A.Rational X) (hy : B.Rational Y) :
    ∑ i ∈ t, (v i).weight * (s i).excessMap (a i) (b i) A B f X Y ≤
    (B.d ((A.map B f).push X ⊔ Y)).toReal + (A.d (X ⊓ (A.map B f).pull Y)).toReal -
      (A.d X).toReal - (B.d Y).toReal := by
  have := Excess.defect_torsion f hx hy
  rw [← Excess.deg_defect f hx hy]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    (Place.sum_deg_reduce_le h t a b _)
  rw [(s i).excessMap_eq_len _ _ f hx hy, Place.len, mul_div_cancel₀ _ (v i).weight_pos.ne']

theorem sum_weight_mul_excess_le
    (h : Pairwise (fun i j => (v i).Coprime (v j)))
    (s : ∀ i, Specialization (v i)) [∀ i, (s i).Good]
    (t : Finset ι) (a b : ι → ℝ) {A : R.Bundle} {X Y : A.Cut}
    (hx : A.Rational X) (hy : A.Rational Y) :
    ∑ i ∈ t, (v i).weight * (s i).excess (a i) (b i) A X Y ≤
    (A.d (X ⊔ Y)).toReal + (A.d (X ⊓ Y)).toReal - (A.d X).toReal - (A.d Y).toReal := by
  simpa using sum_weight_mul_excessMap_le h s t a b (aid _) hx hy

end

namespace Specialization

variable {v : Place R} (s : Specialization v) [s.Good] (a b : ℝ)
  (A B : R.Bundle)

theorem excessMap_eq (f : Mor A.obj B.obj) (X : A.Cut) (Y : B.Cut) :
    s.excessMap a b A B f X Y = width a b * R.rank ((A.map B f).push X ⊔ Y).obj -
      v.len (((v.reduce a b).map f).push (s.sp a b A X) ⊔ s.sp a b B Y).obj := by
  unfold excessMap
  rw [sub_eq_sub_iff_add_eq_add, ← mul_add, R.rank_exchange,
    mul_add, ← Good.len_sp' (s := s) a b A X, ← Good.len_sp' (s := s) a b B Y]
  unfold Place.len
  rw [← add_div, ← add_div, add_comm, R.deg_exchange]

theorem excess_eq (X Y : A.Cut) :
    s.excess a b A X Y = width a b * R.rank (X ⊔ Y).obj -
      v.len (s.sp a b A X ⊔ s.sp a b A Y).obj := by
  simpa using s.excessMap_eq a b A A (aid _) X Y

theorem excessMap_nonneg (f : Mor A.obj B.obj) (X : A.Cut) (Y : B.Cut) :
    0 ≤ s.excessMap a b A B f X Y := by
  rw [s.excessMap_eq, sub_nonneg, ← Good.len_sp' (s := s) a b B]
  refine div_le_div_of_nonneg_right (R.deg_strictMono.monotone ?_) v.weight_pos.le
  refine sup_le (Good.push_sp_le' a b A B f le_sup_left) ?_
  simpa using Good.push_sp_le' (s := s) a b B B (X := Y) (Y := (A.map B f).push X ⊔ Y)
    (aid _) (by simp)

theorem excess_nonneg (X Y : A.Cut) : 0 ≤ s.excess a b A X Y := by
  simpa using s.excessMap_nonneg a b A A (aid _) X Y

end Specialization
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
