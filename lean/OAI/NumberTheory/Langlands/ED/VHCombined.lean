module

public import OAI.NumberTheory.Langlands.ED.MixedChord
public import OAI.NumberTheory.Langlands.ED.VH.RenewalVH
public import OAI.NumberTheory.Langlands.ED.Pairing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
import OAI.NumberTheory.Langlands.ED.Scalar.VHCancel
import OAI.NumberTheory.Langlands.ED.Scalar.Ambient
import OAI.NumberTheory.Langlands.ED.Scalar.Scale
import OAI.NumberTheory.Langlands.ED.Upper.UpperPath

/-! # Degree drop from chord identities -/

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections Scalar Width
open scoped InnerProductSpace

variable [Division] [Division.Laws] [PencilExtension.{0}]

section

variable {R : Arith}
variable [R.Coherent]
variable {d e : Type} [Fintype d] [Fintype e]
variable {D : Set (Width d)}
variable {s : Scalar R} {A : Diagram d R.B} {B : Diagram e R.B}
variable {ι : Type*} [Fintype ι]

public theorem Scalar.Horizontal.bdeg_product_rack
    (ha : s.Horizontal A) (hs : s.Valid) (hb : s.Horizontal B)
    {X} (hx : s.Product A B X)
    (x : ι → d → GaussRat) (y : ι → e → GaussRat) :
    bdeg (X (rack x y)) =
      brank (A 0) * bdeg (B 0) + bdeg (A 0) * brank (B 0) +
        brank (A 0) * brank (B 0) * 2 *
          ∑ i, (⟪s.vec A (asC (x i)), s.vec B (asC (y i))⟫_ℂ).re := by
  have base := (bdeg_iso (hx.splitting.isoAt (Set.mem_univ _) (Set.mem_univ _)
    sum_zero_zero.symm)).trans (bdeg_tensor ..)
  rw [← base, ← hx.rank_zero]
  have horiz := ha.product hb hx
  have fam := horiz.family hs
  have eq := fam.degree_affine (rack x y).mat
  rw [fam.isDegree.eval (Set.mem_univ _)] at eq
  have cost := congrArg Complex.re eq
  rw [Complex.add_re, Complex.ofReal_re, Complex.ofReal_re, rack_mat,
    fam.isDegree.toRect.chord_diff_sum (fam.isDegree.real fam.upper)
      (fun i => leftRow (asC (x i))) (fun i => rightRow (asC (y i)))] at cost
  rw [cost, mul_comm (brank (X 0)) 2, mul_assoc, Finset.mul_sum _ _ (brank (X 0))]
  refine congrArg (fun z => _ + 2 * z) (Finset.sum_congr rfl fun i _ => ?_)
  rw [horiz.dxy_eq hs, ← ha.pair_eq hs hb hx, ← hs.inner_vec ha hb,
    Complex.re_ofReal_mul]
  congr 1
  exact inner_re_symm (𝕜 := ℂ) _ _

end

public theorem VH.of_chord [Arith.DeviationAPI]
    (term : ∀
      {R : Arith}
      [R.Compatible]
      {d e : Type} [Fintype d] [Fintype e]
      {D : Set (Width d)}
      {s : Scalar R} {A : Diagram d R.B} {B : Diagram e R.B}
      (_ : s.Valid) (_ : s.Vertical D A) (_ : s.Horizontal B)
      (x u : d → ℂ) (y v : e → ℂ),
      chordTerm (euler bdeg (joint D Set.univ) (s.prod D Set.univ A B))
        (leftRow x) (rightRow y) (leftRow u) (rightRow v) =
        -brank (B 0) *
          (vgram D A x u * star (gram B y v) +
            s.vomega D A x u * star (s.homega B y v)).re) :
    VH where
  rank hs ha hb _ hw :=
    let h := ha.family hs
    let k := hb.family hs
    h.brank_box ha.zero k (h.isBox k) hw
  cross_degree hs ha hb := ha.bdeg_product_rack hs hb (ha.product_cross hs hb)
  degree := by
    intro R _ s d e _ _ D A B hs ha hb pos ι _ x y
    dsimp only
    have h := ha.dry hs pos
    have k := hb.family hs
    have deg := (h.toFamily.prod k).bdeg_rack (zero_mem_joint h.zero (Set.mem_univ _))
      (h.box_scales h.zero k (h.isBox k)).degree x y
      (h.upper.joint_right_univ.mpr (by rw [corner_inl_rack]; exact h.zero))
    have zero := h.shear_zero k
    unfold shear at zero
    rw [sub_eq_add_neg, ← neg_mul]
    simpa only [rack, h.bdeg_prod_zero k, zero, Finset.sum_const_zero, mul_zero, add_zero,
      term hs ha hb, ← Finset.mul_sum] using deg

end OAI.NumberTheory.Langlands.ED
