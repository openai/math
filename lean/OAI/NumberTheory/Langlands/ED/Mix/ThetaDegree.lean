module

public import OAI.NumberTheory.Langlands.ED.Mix.MixEvents
public import OAI.NumberTheory.Langlands.ED.Pairing

/-!
# Pricing a joint family at the two-pencil test widths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections

abbrev rowC {d : Type} (x : d → GaussRat) := GaussRat.toComplex ∘ x

def multiplier (neg : Bool) : ℝ := if neg then 4 else -4

variable [Division] {R : Arith} {s : Scalar R} {d e : Type} [Fintype d] [Fintype e]
  {A : Diagram d R.B} {B : Diagram e R.B} {J : Diagram (d ⊕ e) R.B}

variable (hs : s.Valid) (ha : s.Horizontal A) (hb : s.Horizontal B) (h : s.Product A B J)
  (x : d → GaussRat) (y : e → GaussRat)

include h in
theorem bdeg_zero : bdeg (J 0) = brank (A 0) * bdeg (B 0) + bdeg (A 0) * brank (B 0) :=
  (bdeg_iso (h.splitting.isoAt (Set.mem_univ _) (Set.mem_univ _) Width.sum_zero_zero.symm)).trans
    (bdeg_tensor ..)

variable [PencilExtension.{0}]
include hs ha

theorem single_degree :
    bdeg (A (-twice x)) = bdeg (A 0) - 2 * brank (A 0) * (gram A (rowC x) (rowC x)).re := by
  rw [ha.gram_diag hs, Complex.ofReal_re]
  have hh := (ha.family hs).isDegree
  have t := hh.toRect.line_sq 0 x (-2)
  simp only [neg_smul, zero_add, hh.eval (Set.mem_univ _)] at t
  replace t := congrArg Complex.re t
  norm_num at t
  rw [twice, t]
  field_simp [ha.pos.ne']
  ring

variable [Division.Laws]
include hb h

theorem theta_degree (neg : Bool) :
    bdeg (J (theta x y neg)) =
      brank (A 0) * bdeg (B (-twice y)) + bdeg (A (-twice x)) * brank (B 0) +
      multiplier neg * (brank (A 0) * brank (B 0)) * (s.pair A B (rowC x) (rowC y)).re := by
  have hj := ha.product hb h
  let c : ℂ := if neg then -1 else 1
  have row : rowC (Sum.elim x (if neg then -y else y)) =
      leftRow (rowC x) + c • rightRow (rowC y) := by
    funext i
    cases neg <;> cases i <;> simp [rowC, c, leftRow, rightRow]
  rw [theta, single_degree hs hj, single_degree hs ha, single_degree hs hb, row, bdeg_zero h,
    Scalar.Product.rank_zero h, ha.pair_eq hs hb h]
  simp only [hj.gram_add_left hs, hj.gram_add_right hs, hj.gram_smul_left hs, hj.gram_smul_right hs,
    ha.gram_left hs hb h, ha.gram_right hs hb h]
  rw [← hj.conj_gram hs (leftRow (rowC x)) (rightRow (rowC y))]
  cases neg <;> simp [c, multiplier] <;> ring

end OAI.NumberTheory.Langlands.ED.Mix
