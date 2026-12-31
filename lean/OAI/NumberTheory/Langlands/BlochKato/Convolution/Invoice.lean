module

public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Ledger
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize

/-!
# Rank and price bookkeeping

Cost and size of the product constraint at width pairs. Transport
through isomorphisms and through cutters. Also elementary rank steps
for showing cutter coverage, via doubling.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Convolution

open ArithmeticIntersections.Packet TimeGroup Set Filter _root_.MeasureTheory
open scoped Pointwise Topology NNReal ENNReal

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] {S : Space}

namespace Ledger

/-- Product constraint on packet of current widths d,e. -/
structure Bill (L : Ledger G S) (M : Mix G S) (I : Ivl S) (d e : ℝ) : Prop where
  denom : I.lo = L.O
  bottom : Neutral M I.lo
  top : Neutral M I.hi
  has : I.Has L.W
  cost : M.p L.W = M.cost d e
  size : I.size L.W = M.bulk d e

namespace Bill

variable {L R : Ledger G S} {M : Mix G S} {I J : Ivl S} {d e d' e' : ℝ} {F : Cut S}

/-- Transfer local bounds through a neutral isomorphism of packets. -/
theorem transfer (h : L.Bill M I d e) (h' : R.Bill M J d e)
    (hp : Price.Core M.p) (iso : F.Iso I J) (hg : M.p F = 0)
    (hw : F.image L.W = R.W)
    (ht : ∀ f, I.Has (L.tri f))
    (ht' : ∀ f, F.image (L.tri f) = R.tri f)
    {k v} (hi : R.Inside M k v) :
    L.Inside M k v := by
  have lift (n a) (ha : R.LocalBid M k n a) : L.LocalBid M k n a := by
    filter_upwards [ha] with s hs
    unfold offer
    rw [← h.denom]
    apply hp.bid_image iso (h.has.inf (ht _)) hg h.bottom.zero h.top.zero
      h'.bottom.zero h'.top.zero (h.top.bid n)
    rwa [iso.image_inf h.has, hw, ht', h'.denom]
  exact ⟨fun _ _ ha => lift _ _ (hi.weak _ _ ha), fun _ ha => (hi.strong _ ha).mono
    (fun _ h => lift _ _ h)⟩

/-- Outside loss through a neutral epic (Price's perspective lemma). -/
theorem loss (h : L.Bill M I d e) (h' : R.Bill M J d' e')
    (hp : Price.Core M.p) (hom : F.Hom I J) (epi : F.ran = J.hi) (hg : M.p F = 0)
    (hw : F.image L.W = R.W)
    {f} (ht : ∀ r : Profile G, (∀ z, r z ≤ f z) → L.tri r ≤ F.ker)
    (hk : M.p F.ker = 0) :
    L.Loss M f d' e' := by
  let K : Ivl S := ⟨F.ker, I.hi, hom.rel.has_ker.2⟩
  have kw : K.Has (L.W ⊔ F.ker) := ⟨le_sup_right, (h.has.sup hom.rel.has_ker).2⟩
  have kh : F.Hom K J := ⟨⟨Cut.prod_le.mpr ⟨le_rfl, hom.mulVal.ge⟩, hom.rel.2⟩, hom.dom, hom.mulVal⟩
  have iso := kh.iso rfl epi
  refine ⟨F.ker, ht, hk, ?_, ?_⟩
  · rw [← hp.image iso kw hg hk h.top.zero h'.bottom.zero h'.top.zero,
      Cut.image_sup_ker, hw, h'.cost]
  · rw [← Cut.gap_eq, ← hom.size_image_eq_gap h.has, hw, h'.size]

end Bill

end Ledger

namespace Repayment

/-- Rank of an image in a quotient is bounded by the sum of ranks of
images in any two further quotients jointly detecting it. -/
theorem detect {T A B : Cut S} (hab : (T ⊔ A) ⊓ (T ⊔ B) = T) (W : Cut S) :
    W.gap T ≤ (W ⊔ A).gap (T ⊔ A) + (W ⊔ B).gap (T ⊔ B) :=
  le_trans (Cut.gap_mono (le_inf le_sup_left le_sup_left) hab.le) (Cut.gap_inf ..)

theorem detect_of_disjoint {F A B : Cut S} {I J : Ivl S} (hom : F.Hom I J)
    (ha : I.Has A) (hb : I.Has B) (hab : F.image A ⊓ F.image B = J.lo) :
    (F.ker ⊔ A) ⊓ (F.ker ⊔ B) = F.ker := by
  have h : F.rev.image J.lo = F.ker := by
    rw [← hom.mulVal, ← F.image_ker, hom.rev_image_image hom.rel.has_ker, sup_idem]
  rw [← hab, hom.rev_image_inf (hom.rel.has_image A),
    hom.rev_image_image ha, hom.rev_image_image hb] at h
  rwa [sup_comm, sup_comm _ B]

/-- For X within a divisor cap A, reduction in rank under a quotient
cannot exceed that for A itself. -/
theorem shrink (I : Ivl S) {X A : Cut S} (hx : X ≤ A) (T : Cut S) :
    I.size X - X.gap T ≤ I.size A - A.gap T := by
  rw [I.gap_eq_size_sub_size, sub_sub_cancel,
    I.gap_eq_size_sub_size, sub_sub_cancel]
  exact I.size_mono (inf_le_inf hx le_rfl)

theorem doubling {α : Type*} (good : α → Prop) (x : α → ℝ)
    (C : ℝ) (hc : ∀ i, good i → x i ≤ C)
    (step : ∀ i, good i → ∃ j, good j ∧ x i + x i ≤ x j)
    (i) (hi : good i) : x i ≤ 0 := by
  let Z := x '' {i | good i}
  have h : x i ∈ Z := ⟨i, hi, rfl⟩
  have hb : BddAbove Z := ⟨C, by rintro _ ⟨i, hi, rfl⟩; exact hc i hi⟩
  refine le_trans (le_csSup hb h) ?_
  suffices sSup Z ≤ sSup Z / 2 by linarith
  apply csSup_le ⟨_, h⟩
  rintro _ ⟨j, hj, rfl⟩
  obtain ⟨k, hk, hjk⟩ := step j hj
  linarith [hjk.trans (le_csSup hb ⟨k, hk, rfl⟩)]

end Repayment

end OAI.NumberTheory.Langlands.BlochKato.Convolution
