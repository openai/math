module

public import OAI.NumberTheory.Langlands.ED.Family
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-!
# Real part of the degree tangent

On Gaussian-rational marks; not normalized by rank.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Scalar

open ArithmeticIntersections Arith
open scoped ComplexConjugate

variable {d e : Type} [Fintype d] [Fintype e]

abbrev asC (x : d → GaussRat) : d → ℂ := GaussRat.toComplex ∘ x

omit [Fintype d] [Fintype e] in
theorem asC_left (x : d → GaussRat) :
    asC (leftRow (e := e) x) = leftRow (asC x) := by
  ext1 i
  cases i <;> simp [asC]

omit [Fintype d] [Fintype e] in
theorem asC_right (y : e → GaussRat) :
    asC (rightRow (d := d) y) = rightRow (asC y) := by
  ext1 i
  cases i <;> simp [asC]

variable [Division]
variable {R : Arith}
variable {D : Set (Width d)}
variable {s : Scalar R} {A : Diagram d R.B} {B : Diagram e R.B}

def bend (D : Set (Width d)) (A : Diagram d R.B) (x y : d → GaussRat) : ℝ :=
  (dxy (asC x) (asC y) (euler bdeg D A) 0).re

namespace Family

open CategoryTheory.Langlands

variable [PencilExtension.{0}]
variable (ha : s.Family D A) (x y z : d → GaussRat)
include ha

theorem bend_comm : bend D A x y = bend D A y x := by
  unfold bend
  rw [← Complex.conj_re (dxy (asC x) ..), (ha.isDegree.real ha.upper).conj_dxy (star_zero _)]

theorem bend_add : bend D A (x + y) z = bend D A x z + bend D A y z := by
  have h : asC (x + y) = asC x + asC y := funext fun _ => map_add _ _ _
  unfold bend
  rw [h, ha.isDegree.toRect.dxy_add_left, Pi.add_apply, Complex.add_re]

theorem bend_smul (q : ℚ) : bend D A (q • x) y = q * bend D A x y := by
  have h : asC (q • x) = ((q:ℝ):ℂ) • asC x := by ext1 i; simp [asC, Rat.smul_def]
  unfold bend
  rw [h, ha.isDegree.toRect.dxy_smul_left, Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]

theorem bend_compare {E} (hb : s.Family E B)
    {M : Matrix d e GaussRat} (h : Compares D A E B M) (x' y' : e → GaussRat)
    (hx : rowAct M (asC x) = asC x') (hy : rowAct M (asC y) = asC y') :
    bend D A x y = bend E B x' y' := by
  unfold bend
  rw [dxy_matAct _ (ha.compare_degree hb h), map_zero, hx, hy]

theorem bdeg_zero_eval (zero : 0 ∈ D) :
    euler bdeg D A 0 = bdeg (A 0) := by
  rw [← Width.mat_zero, ha.isDegree.eval zero]

theorem brank_zero_eval (zero : 0 ∈ D) :
    euler brank D A 0 = brank (A 0) := by
  rw [← Width.mat_zero, ha.isRank.eval zero]

omit [PencilExtension] in
theorem twice_mem (zero : 0 ∈ D) : twice x ∈ D :=
  ha.upper.up zero (by rw [sub_zero]; exact (Width.nonneg_sq x).smul (by norm_num))

theorem bdeg_twice (zero : 0 ∈ D) :
    bdeg (A (twice x)) = bdeg (A 0) + 2 * bend D A x x := by
  have h : (bdeg (A (twice x)) : ℂ) =
      bdeg (A 0) + 2 * dxy (asC x) (asC x) (euler bdeg D A) 0 := by
    rw [← ha.isDegree.eval (ha.twice_mem x zero), ← ha.bdeg_zero_eval zero, dxy,
      ← ha.isDegree.aff, zero_add, twice, Width.mat_smul, Width.mat_sq, Rat.cast_ofNat]
  simpa only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero, bend] using congrArg Complex.re h

theorem bdeg_twice_add (zero : 0 ∈ D) :
    bdeg (A (twice (x+y))) =
      bdeg (A (twice x)) + bdeg (A (twice y)) - bdeg (A 0) + 4 * bend D A x y := by
  rw [ha.bdeg_twice _ zero, ha.bdeg_twice _ zero, ha.bdeg_twice _ zero,
    ha.bend_add, ha.bend_comm x, ha.bend_comm y, ha.bend_add, ha.bend_add, ha.bend_comm y x]
  ring

/-- First factor as spectator. -/
theorem bend_split {E} (hb : s.Family E B)
    {X} (hx : IsBox s.target (tensorBi _) D E A B X)
    (zero : 0 ∈ D) (deg : bdeg (A 0) = 0) (x y : e → GaussRat) :
    bend (joint D E) X (rightRow x) (rightRow y) = brank (A 0) * bend E B x y := by
  have split (V) :
      euler bdeg (joint D E) X (sumMat 0 V) = brank (A 0) * euler bdeg E B V := by
    rw [ha.split_degree hb hx, ha.brank_zero_eval zero, ha.bdeg_zero_eval zero, deg,
      Complex.ofReal_zero, zero_mul, add_zero]
  have split0 :
      euler bdeg (joint D E) X 0 = brank (A 0) * euler bdeg E B 0 := by
    simpa using split 0
  unfold bend dxy
  rw [asC_right, asC_right, zero_add, dir_right, split, split0, zero_add,
    ← mul_sub, Complex.re_ofReal_mul]

end Family
end OAI.NumberTheory.Langlands.ED.Scalar
