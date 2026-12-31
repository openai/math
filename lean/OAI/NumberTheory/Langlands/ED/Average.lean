module

public import OAI.NumberTheory.Langlands.ED.Pairing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation
import OAI.NumberTheory.Langlands.ED.Scalar.Ambient

/-! # Horizontal slopes along a line -/

public section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections Arith
open scoped Ac ComplexConjugate

variable {R : Arith}

theorem avg_eq (X : R.B) : Bundle.avg X = bdeg X / brank X := rfl

theorem avg_iso {X Y : R.B} (i : IsoA X Y) : Bundle.avg X = Bundle.avg Y := by
  rw [avg_eq, avg_eq, bdeg_iso i, brank_iso i]

theorem avg_tensor {X Y : R.B} (hx : brank X ≠ 0) (hy : brank Y ≠ 0) :
    Bundle.avg (X ⊗ₒ Y) = Bundle.avg X + Bundle.avg Y := by
  rw [avg_eq, avg_eq, avg_eq, bdeg_tensor, brank_tensor, add_div,
    mul_div_mul_left _ _ hx, mul_div_mul_right _ _ hy, add_comm]

namespace Scalar

variable [Division] [PencilExtension.{0}]
variable {d : Type} [Fintype d]
variable {s : Scalar R} {A : Diagram d R.B}

theorem Family.bdeg_add_smul [R.Coherent] (ha : s.Family Set.univ A)
    (W V : Width d) (k : ℚ) :
    bdeg (A (W + k • V)) = bdeg (A W) + k * (bdeg (A V) - bdeg (A 0)) := by
  have eqn (Z : Width d) :
      (bdeg (A Z) : ℂ) = bdeg (A 0) + ha.isDegree.poly.diff 0 Z.mat :=
    (ha.isDegree.eval (Set.mem_univ Z)).symm.trans (ha.degree_affine _)
  apply Complex.ofReal_injective
  push_cast
  rw [eqn, eqn W, eqn V, Width.mat_add, Width.mat_smul, map_add, map_smul, smul_eq_mul]
  ring

namespace Horizontal

variable (ha : s.Horizontal A) (hs : s.Valid)
include ha hs

section
variable [R.Coherent]

theorem avg_add_sq (W : Width d) (x : d → GaussRat) (k : ℚ) :
    Bundle.avg (A (W + k • Width.sq x)) = Bundle.avg (A W) +
      k * (gram A (GaussRat.toComplex ∘ x) (GaussRat.toComplex ∘ x)).re := by
  rw [avg_eq, avg_eq, (ha.family hs).bdeg_add_smul, add_div, mul_div_assoc,
    ha.rank hs, ha.rank hs W, ha.gram_diag hs, Complex.ofReal_re]

theorem avg_add_twice (W : Width d) (x : d → GaussRat) (k : ℚ) :
    Bundle.avg (A (W + k • twice x)) = Bundle.avg (A W) +
      k * (2 * (gram A (GaussRat.toComplex ∘ x) (GaussRat.toComplex ∘ x)).re) := by
  rw [twice, smul_smul, ha.avg_add_sq hs, Rat.cast_mul, Rat.cast_ofNat, mul_assoc]

end

theorem avg_sum {e : Type} [Fintype e] {B : Diagram e R.B} {X : Diagram (d ⊕ e) R.B}
    (hb : s.Horizontal B) (h : s.Product A B X) (W V) :
    Bundle.avg (X (Width.sum W V)) = Bundle.avg (A W) + Bundle.avg (B V) :=
  (avg_iso (h.splitting.isoAt (Set.mem_univ W) (Set.mem_univ V) rfl)).trans
    (avg_tensor (ha.pos_every hs W).ne' (hb.pos_every hs V).ne')

variable [R.Coherent] [Division.Laws] {X : Diagram (d ⊕ d) R.B}

theorem gram_hyperbolic (h : s.Product A A X) (x : d → ℂ) (a b : ℝ) :
    let y : d ⊕ d → ℂ := (a:ℂ) • leftRow x + (b:ℂ) • rightRow x
    (gram X y y).re =
      (a+b)^2 * (gram A x x).re -
      2*a*b * ((gram A x x).re - ‖s.vec A x‖^2) := by
  have hx := ha.product ha h
  have lp := (ha.pair_eq hs ha h x x).symm.trans (ha.pair_self hs x)
  have rp : gram X (rightRow x) (leftRow x) = ((‖s.vec A x‖^2 : ℝ):ℂ) := by
    rw [← hx.conj_gram hs, lp, Complex.conj_ofReal]
  simp only [hx.gram_add_left hs, hx.gram_add_right hs, hx.gram_smul_left hs,
    hx.gram_smul_right hs, Complex.conj_ofReal, ha.gram_left hs ha h,
    ha.gram_right hs ha h, lp, rp, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  ring

end Horizontal
end Scalar
end OAI.NumberTheory.Langlands.ED
