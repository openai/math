module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Mask
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Glued

/-!
# Masked offers and stitching criterion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


namespace Segment

open Set RankIcc

variable {H M c d : ℝ} {L R S : Segment H}

/-- A mask, a base `p` between cost c and free, and `q` between
`p` and a drop by M. -/
structure Offer (S : Segment H) (M c : ℝ) where
  mask : S.Mask
  p : S.W
  q : S.W
  nonneg : 0 ≤ M
  posted : mask.Posted p c
  le : q ≤ p
  floor : S.crop M p ≤ q

lemma Offer.posted' (A : Offer S M c) : A.mask.Posted A.q (c+M) where
  nonneg := add_nonneg A.posted.nonneg A.nonneg
  le := A.le.trans A.posted.le
  floor := by
    rw [add_comm,← S.crop_crop A.nonneg A.posted.nonneg]
    exact (S.crop_mono _ A.posted.floor).trans A.floor

/-- Gaps of a single posted cut. -/
lemma Mask.linear {A : S.Mask} {x} (hx : A.Posted x c) {t u}
    (ht : t ∈ Icc c H) (hu : u ∈ Icc c H) :
    gap (S.atPrice x t) (S.atPrice x u) = S.density A.d * max (t-u) 0 := by
  have e := Mask.cost hx hx ht hu
  rw [gap_self_shift,S.mass,neg_neg, ← A.density, add_mul] at e
  exact add_right_cancel e.symm

namespace Sewn

variable (T : Sewn L R S)

lemma price_left (hs : T.Sharp) {P : L.Mask} {Q : R.Mask} {x x' y} {t u}
    (hx : P.Posted x c) (hx' : P.Posted x' c) (hy : Q.Posted y d)
    (ht : t ∈ Icc (c+d) H) (hu : u ∈ Icc (c+d) H) :
    T.atGap x y x' y t u = R.density Q.d * gap (L.atPrice x t) (L.atPrice x' u) := by
  have a : Icc (c+d) H ⊆ Icc c H := Icc_subset_Icc_left (le_add_of_nonneg_right hy.nonneg)
  have b : Icc (c+d) H ⊆ Icc d H := Icc_subset_Icc_left (le_add_of_nonneg_left hx.nonneg)
  have e := T.cost hs hx hy hx' hy ht hu
  rw [← T.shift_left,T.gaps_left,Mask.cost hx hx' (a ht) (a hu),
    Mask.linear hy (b ht) (b hu)] at e
  rw [eq_sub_of_add_eq Q.density] at e ⊢
  linear_combination -e

/-- Convolution call property for a pair of offers. -/
def Match (A : Offer L M c) (B : Offer R M d) :=
  Glued (Ioo (c+d+M) H) M (L.density A.mask.d * R.density B.mask.d)
    (T.atGap A.q B.p A.p B.p)
    (T.atGap A.p B.q A.p B.p)
    (T.atGap A.q B.p A.p B.q)

/-- Interface on a coupling for mask algebra. -/
structure Stitch : Prop where
  sharp : T.Sharp
  calls {M c d : ℝ} (A : Offer L M c) (B : Offer R M d) : T.Match A B

end Sewn
end Segment

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
