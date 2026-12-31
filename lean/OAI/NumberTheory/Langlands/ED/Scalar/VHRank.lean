module

public import OAI.NumberTheory.Langlands.ED.Scalar.VHDry
public import OAI.NumberTheory.Langlands.ED.Scalar.VHShear
public import OAI.NumberTheory.Langlands.ED.Width.WidthBlock
import OAI.NumberTheory.Langlands.ED.Scalar.Scale
import OAI.NumberTheory.Langlands.ED.Upper.UpperPath

/-!
# Product with an all-width family

Rank ignores mixed and right widths. At a row-square width the degree
also has two pure contributions and one linear shear term. No affine
hypothesis here.
-/

public section

namespace OAI.NumberTheory.Langlands.ED.Scalar

open CategoryTheory.Langlands

open ArithmeticIntersections Arith

section
variable {d e : Type}

private theorem twice_left (x : d → GaussRat) :
    twice (leftRow (e := e) x) = (twice x).sum 0 := by
  apply Width.ext
  rintro (i|i) (j|j) <;> simp [twice]

private theorem twice_right (y : e → GaussRat) :
    twice (rightRow (d := d) y) = (0 : Width d).sum (twice y) := by
  apply Width.ext
  rintro (i|i) (j|j) <;> simp [twice]

theorem corner_twice_blocks (x : d → GaussRat) (y : e → GaussRat) :
    (twice (leftRow x + rightRow y)).corner Sum.inl = twice x := by
  have h : (leftRow x + rightRow y) ∘ Sum.inl = x := by ext1 i; simp
  change twice ((leftRow x + rightRow y) ∘ Sum.inl) = _
  rw [h]

private theorem stretch_zero_tag (W : Width (d ⊕ e)) :
    stretch tag 0 W.mat = ((W.corner Sum.inl).sum 0).mat := by
  rw [mat_sum, Width.mat_zero]
  ext i j
  cases i <;> cases j <;> simp [stretch_apply, tag, sumMat]
  rfl

end

variable [Division] [Division.Laws] [PencilExtension.{0}]
variable {R : Arith}
variable {d e : Type} [Fintype d] [Fintype e]
variable {D : Set (Width d)}
variable {s : Scalar R} {A : Diagram d R.B} {B : Diagram e R.B}

omit [Division.Laws] in
theorem Family.brank_box [Coherent R] (ha : s.Family D A) (zero : 0 ∈ D)
    (hb : s.Family Set.univ B)
    {X} (h : IsBox s.target (tensorBi _) D Set.univ A B X)
    {W : Width (d ⊕ e)} (hw : W.corner Sum.inl ∈ D) :
    brank (X W) = brank (A (W.corner Sum.inl)) * brank (B 0) := by
  have rank := (ha.box hb h).isRank
  have eq := (ha.box_scales zero hb h).rank W.mat 0
  rw [stretch_zero_tag, rank.eval (sum_mem_joint hw (Set.mem_univ _)),
    rank.eval (ha.upper.joint_right_univ.mpr hw)] at eq
  exact (Complex.ofReal_injective eq).symm.trans
    ((brank_iso (h.splitting.iso hw (Set.mem_univ _))).trans (brank_tensor ..))

namespace Dry

variable (ha : s.Dry D A) (hb : s.Family Set.univ B)
include ha hb

theorem bdeg_prod_sum {W : Width d} (hw : W ∈ D) (V : Width e) :
    bdeg (s.prod D Set.univ A B (W.sum V)) = brank (A W) * bdeg (B V) := by
  refine (bdeg_iso ((ha.isBox hb).splitting.iso hw (Set.mem_univ _))).trans
    ((bdeg_tensor ..).trans ?_)
  rw [show bdeg (A W) = 0 from (ha.neutral _ hw).deg, zero_mul, add_zero]

theorem bdeg_prod_zero :
    bdeg (s.prod D Set.univ A B 0) = brank (A 0) * bdeg (B 0) := by
  rw [← ha.bdeg_prod_sum hb ha.zero 0, Width.sum_zero_zero]

theorem bdeg_prod_twice (x : d → GaussRat) (y : e → GaussRat) :
    bdeg (s.prod D Set.univ A B (twice (leftRow x + rightRow y))) =
      brank (A (twice x)) * bdeg (B 0) +
        brank (A 0) * (bdeg (B (twice y)) - bdeg (B 0)) +
        4 * s.shear D A B x y := by
  rw [(ha.toFamily.prod hb).bdeg_twice_add _ _ (zero_mem_joint ha.zero (Set.mem_univ _)),
    twice_left, twice_right, ha.bdeg_prod_sum hb (ha.twice_mem x ha.zero),
    ha.bdeg_prod_sum hb ha.zero, ha.bdeg_prod_zero hb, mul_sub, ← add_sub_assoc]
  rfl

theorem brank_prod [Coherent R] {W : Width (d ⊕ e)} (hw : W.corner Sum.inl ∈ D) :
    brank (s.prod D Set.univ A B W) = brank (A (W.corner Sum.inl)) * brank (B 0) :=
  ha.brank_box ha.zero hb (ha.isBox hb) hw

theorem brank_prod_twice [Coherent R] (x : d → GaussRat) (y : e → GaussRat) :
    brank (s.prod D Set.univ A B (twice (leftRow x + rightRow y))) =
      brank (A (twice x)) * brank (B 0) := by
  rw [ha.brank_prod hb, corner_twice_blocks]
  rw [corner_twice_blocks]
  exact ha.twice_mem x ha.zero

end Dry
end OAI.NumberTheory.Langlands.ED.Scalar
