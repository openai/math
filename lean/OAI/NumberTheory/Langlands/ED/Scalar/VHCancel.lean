module

public import OAI.NumberTheory.Langlands.ED.Scalar.VHRank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ED.PencilPath
import OAI.NumberTheory.Langlands.ED.Width.WidthCone
import Mathlib.Tactic.Linarith

/-!
# Cancellation of the linear shear

Variant of the manuscript quartet argument. In the negative of a
small square direction we can still stay in the vertical domain;
hence an epi from two copies at the base onto the required positive
square width. This is also true when joining the vertical mark with
a horizontal mark. Negative slope violation can therefore grow by
at most two from the base. Test at skew price the slope of the
horizontal family at zero. Rank ignores the mixed block and the
vertical family is neutral, so we get a one-sided bound on shear,
proportional to vertical base rank, otherwise independent of the
vertical family and mark.

Duplicate vertical and take the 3/5, 4/5 combination of the two
copies of the mark. Its negative square is still allowed, and shear
normalized by base rank grows by 7/5. Iterate.

We have used all Hermitian widths throughout; no need for
approximation of rotations.
-/

namespace OAI.NumberTheory.Langlands.ED.Scalar

open ArithmeticIntersections Arith
open Filter Topology

lemma Family.loss_twice
    [Division] [PencilExtension.{0}]
    {R : Arith} [Coherent R] {d : Type} [Fintype d] {s : Scalar R}
    {A : Diagram d R.B} {D}
    (ha : s.Family D A) {x : d → GaussRat} (h : -twice x ∈ D) (t : ℝ) :
    t * brank (A (twice x)) - bdeg (A (twice x)) ≤ 2 * Bundle.dNeg (A 0) t := by
  have hf : SendsShort s.target R.obj := fun _ _ _ _ _ h => h
  have epi := ha.pencil.sq_epic ha.effective ha.upper hf (show 0 - twice x ∈ D by rwa [zero_sub])
  have g := (Bundle.bip (A 0) (A 0)).epic_le_dNeg epi t
  erw [zero_add, rk_obj, Bundle.dNeg_bip] at g
  rw [two_mul]
  exact g

section Geometry

variable {d : Type} [Fintype d] {D : Set (Width d)}

private theorem double_mem (hd : Upper D)
    {x} (h : -twice x ∈ D) :
    -twice ((3/5:ℚ) • leftRow x + (4/5:ℚ) • rightRow x) ∈ joint D D := by
  apply (hd.joint hd).up (sum_mem_joint h h)
  have eq :
      -twice ((3/5:ℚ) • leftRow x + (4/5:ℚ) • rightRow x) - (-twice x).sum (-twice x) =
        twice ((4/5:ℚ) • leftRow x - (3/5:ℚ) • rightRow x) := by
    apply Width.ext
    rintro (i|i) (j|j) <;> simp [twice, Rat.smul_def] <;> ring
  rw [eq]
  exact (Width.nonneg_sq _).smul (by norm_num)

private theorem scale_mem (hd : Upper D) (hz : 0 ∈ D) (x) :
    ∃ q : ℚ, 0 < q ∧ -twice (q • x) ∈ D := by
  have t : Tendsto (fun q : ℚ => q ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℚ) (x := 𝓝 0)).pow 2
  have pos : ∀ᶠ q : ℚ in 𝓝[>] 0, 0 < q := self_mem_nhdsWithin
  obtain ⟨q,hq,h⟩ := (pos.and
    ((t.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually
      (hd.eventually_sub_smul hz (twice x)))).exists
  refine ⟨q,hq,?_⟩
  rw [twice, Width.sq_smul, smul_comm]
  rwa [zero_sub] at h

end Geometry

namespace Dry

variable [Division] [Division.Laws] [PencilExtension.{0}]
variable {R : Arith}
variable [R.Compatible]
variable [DeviationAPI]
variable {d e : Type} [Fintype d] [Fintype e]
variable {D : Set (Width d)}
variable {s : Scalar R} {A : Diagram d R.B} {B : Diagram e R.B}

private theorem dNeg_zero_prod (ha : s.Dry D A) (hb : s.Family Set.univ B) (t) :
    Bundle.dNeg (s.prod D Set.univ A B 0) t ≤
      brank (A 0) * Bundle.dNeg (B 0) t := by
  have i := (ha.isBox hb).splitting.isoAt ha.zero (Set.mem_univ _) Width.sum_zero_zero.symm
  have j := Bundle.dNeg_iso _ (Bundle.tensor (A 0) (B 0)) (R.obj.iso i) t
  have n := ha.neutral _ ha.zero
  erw [Bundle.neutral_iff_dAbs] at n
  have z := le_antisymm ((Bundle.dNeg_le_dAbs ..).trans n.le) (Bundle.dNeg_nonneg ..)
  have h := Bundle.dNeg_tensor_le (A 0) (B 0) 0 t
  rw [z, mul_zero, zero_add, zero_add] at h
  exact j.le.trans h

private noncomputable def bias (B : Diagram e R.B) (y : e → GaussRat) : ℝ :=
  (bdeg (B 0) - bdeg (B (twice y)) - 2 * Bundle.dNeg (B 0) (Bundle.avg (B 0))) / 4

private theorem shear_lower (ha : s.Dry D A) (hb : s.Family Set.univ B)
    (y : e → GaussRat) (n : ℕ) {x} (hx : -twice x ∈ D) :
    (5/7)^n * bias B y * brank (A 0) ≤ s.shear D A B x y := by
  induction n generalizing d with
  | zero =>
    have w : -twice (leftRow x + rightRow y) ∈ joint D (Set.univ (α := Width e)) := by
      apply ha.upper.joint_right_univ.mpr
      change -((twice _).corner Sum.inl) ∈ D
      rwa [corner_twice_blocks]
    have loss := ((ha.toFamily.prod hb).loss_twice w (Bundle.avg (B 0))).trans
      (mul_le_mul_of_nonneg_left (ha.dNeg_zero_prod hb _) (by norm_num))
    rw [ha.brank_prod_twice hb, ha.bdeg_prod_twice hb,
      mul_left_comm, show Bundle.avg (B 0) * brank (B 0) = bdeg (B 0)
        from Bundle.avg_mul_rank _] at loss
    rw [bias]
    linarith only [loss]
  | succ n ih =>
    have dbl := ha.prod ha
    have rank : brank (s.prod D D A A 0) = brank (A 0) * brank (A 0) :=
      (brank_iso ((ha.isBox ha.toFamily).splitting.isoAt ha.zero ha.zero
        Width.sum_zero_zero.symm)).trans (brank_tensor ..)
    have h := ih dbl (double_mem ha.upper hx)
    rw [rank, dbl.shear_add hb, dbl.shear_smul hb, dbl.shear_smul hb,
      ha.shear_self_swap hb, ha.shear_self_right hb ha.zero ha.degree_zero] at h
    push_cast at h
    apply le_of_mul_le_mul_left _ ha.pos
    rw [pow_succ]
    linarith only [h]

private theorem shear_nonneg (ha : s.Dry D A) (hb : s.Family Set.univ B)
    (x : d → GaussRat) (y : e → GaussRat) :
    0 ≤ s.shear D A B x y := by
  obtain ⟨q,pos,hq⟩ := scale_mem ha.upper ha.zero x
  apply le_of_mul_le_mul_left _ (Rat.cast_pos (K := ℝ) |>.mpr pos)
  rw [mul_zero, ← ha.shear_smul hb]
  have t := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 5/7)
    (by norm_num)).mul_const (bias B y)).mul_const (brank (A 0))
  rw [zero_mul, zero_mul] at t
  exact le_of_tendsto t (.of_forall (fun n => ha.shear_lower hb y n hq))

public theorem shear_zero (ha : s.Dry D A) (hb : s.Family Set.univ B)
    (x : d → GaussRat) (y : e → GaussRat) :
    s.shear D A B x y = 0 := by
  have h := ha.shear_nonneg hb ((-1:ℚ) • x) y
  rw [ha.shear_smul hb, Rat.cast_neg, Rat.cast_one, neg_one_mul, neg_nonneg] at h
  exact le_antisymm h (ha.shear_nonneg hb x y)

end Dry
end OAI.NumberTheory.Langlands.ED.Scalar
