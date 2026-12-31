module

public import OAI.NumberTheory.Langlands.BZ.GenericTheory
public import OAI.NumberTheory.Langlands.BZ.Irr.Multiplicity
public import OAI.NumberTheory.Langlands.BZ.Unlinked

/-!
# Langlands classification

Upper normalized induction. A multisegment gives the irreducible
quotient of the induction of its segments ordered with decreasing
exponent; or subrepresentation for increasing exponent. These conditions
characterize that irreducible, and its multiplicity in the induction
is one (so also uniqueness of the maximal submodule or irreducible
submodule, respectively). Pairwise unlinked characterize genericity;
then the induction is already irreducible, in any order.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

class Classification (K : Type) [NontriviallyNormedField K] : Prop
    extends GenericTheory K where
  blocks_ofBlocks [LocalFld K] [IsUltrametricDist K] (m : Multiset (Seg K)) :
    (Irr.ofBlocks m).blocks = m
  ofBlocks_blocks [LocalFld K] [IsUltrametricDist K] (x : Irr K) :
    Irr.ofBlocks x.blocks = x

  embeds_induce_st_iff [LocalFld K] [IsUltrametricDist K] (x : Irr K) {l : List (Seg K)}
      (hl : l.Pairwise (fun s t => s.exp ≤ t.exp)) :
    x.Embeds (induce (l.map Seg.st)) ↔ x.blocks = ↑l
  quotOf_induce_st_iff [LocalFld K] [IsUltrametricDist K] (x : Irr K) {l : List (Seg K)}
      (hl : l.Pairwise (fun s t => t.exp ≤ s.exp)) :
    x.QuotOf (induce (l.map Seg.st)) ↔ x.blocks = ↑l
  multiplicity_ofBlocks [LocalFld K] [IsUltrametricDist K] (l : List (Seg K)) :
    (Irr.ofBlocks (Multiset.ofList l)).multiplicity (induce (l.map Seg.st)) = 1

  expand_blocks [LocalFld K] [IsUltrametricDist K] (x : Irr K) :
    expand x.blocks = x.support
  blocks_dual [LocalFld K] [IsUltrametricDist K] (x : Irr K) :
    x.dual.blocks = x.blocks.map Seg.dual
  blocks_conjugate [LocalFld K] [IsUltrametricDist K] (x : Irr K) :
    x.conjugate.blocks = x.blocks.map Seg.conjugate
  blocks_hermDual [LocalFld K] [IsUltrametricDist K] (x : Irr K) :
    x.hermDual.blocks = x.blocks.map Seg.hermDual
  blocks_twist [LocalFld K] [IsUltrametricDist K] (x : Irr K) (χ : LocalChar K) :
    (x.twist χ).blocks = x.blocks.map (fun s => s.twist χ)
  generic_iff_unlinked [LocalFld K] [IsUltrametricDist K] (x : Irr K) :
    x.Generic ↔ PairwiseUnlinked x.blocks
  blocks_st [LocalFld K] [IsUltrametricDist K] (s : Seg K) :
    s.st.blocks = {s}
  slope_st [LocalFld K] [IsUltrametricDist K] (s : Seg K) :
    s.st.slope = s.exp
  embeds_st [LocalFld K] [IsUltrametricDist K] (s : Seg K) :
    s.st.Embeds (induce (s.letters.map Letter.toIrr))
  quotOf_st [LocalFld K] [IsUltrametricDist K] (s : Seg K) :
    s.st.QuotOf (induce (s.letters.reverse.map Letter.toIrr))
  induce_st [LocalFld K] [IsUltrametricDist K] {l : List (Seg K)}
      (hl : PairwiseUnlinked (Multiset.ofList l)) :
    (induce (l.map Seg.st)).Irred ∧ Irr.ofRep (induce (l.map Seg.st)) = Irr.ofBlocks (Multiset.ofList l)
  prodAt_unlinked [LocalFld K] [IsUltrametricDist K] {a b n : ℕ}
      {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}
      (hu : PairwiseUnlinked ((Irr.ofRep π).blocks + (Irr.ofRep τ).blocks))
      (h : a + b = n) (hπ : π.Irred) (hτ : τ.Irred) :
    (prodAt h π τ).Irred ∧
    (Irr.ofRep (prodAt h π τ)).blocks = (Irr.ofRep π).blocks + (Irr.ofRep τ).blocks

abbrev AllClassification : Prop := ∀ (K : Type) [NontriviallyNormedField K], Classification K

namespace Irr

export Classification (
  blocks_ofBlocks
  ofBlocks_blocks
  embeds_induce_st_iff
  quotOf_induce_st_iff
  multiplicity_ofBlocks
  expand_blocks
  blocks_dual
  blocks_conjugate
  blocks_hermDual
  blocks_twist
  generic_iff_unlinked)

end Irr

namespace Seg

export Classification (
  blocks_st
  slope_st
  embeds_st
  quotOf_st)

end Seg

namespace PairwiseUnlinked

export Classification (
  induce_st
  prodAt_unlinked)

end PairwiseUnlinked

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] [Classification K]

namespace Irr

lemma blocks_injective : Function.Injective (blocks (K := K)) :=
  Function.LeftInverse.injective ofBlocks_blocks

lemma ofBlocks_injective : Function.Injective (ofBlocks (K := K)) :=
  Function.LeftInverse.injective blocks_ofBlocks

lemma blocks_eq_iff (x : Irr K) (m : Multiset (Seg K)) :
    x.blocks = m ↔ x = ofBlocks m := by
  rw [← ofBlocks_injective.eq_iff, ofBlocks_blocks]

lemma sum_blocks_rank (x : Irr K) :
    (x.blocks.map Seg.rank).sum = x.rank :=
  congrArg rank x.ofBlocks_blocks

lemma support_ofBlocks (m : Multiset (Seg K)) :
    (ofBlocks m).support = expand m := by
  rw [← expand_blocks, blocks_ofBlocks]

lemma generic_ofBlocks_iff (m : Multiset (Seg K)) :
    (ofBlocks m).Generic ↔ PairwiseUnlinked m := by
  rw [generic_iff_unlinked, blocks_ofBlocks]

lemma tempered_ofBlocks_iff (m : Multiset (Seg K)) :
    (ofBlocks m).Tempered ↔ ∀ s ∈ m, s.exp = 0 := by
  rw [Tempered, blocks_ofBlocks]

lemma Generic.unlinked {x : Irr K} (hx : x.Generic) : PairwiseUnlinked x.blocks :=
  (generic_iff_unlinked x).mp hx

lemma Generic.blocks_eq {x : Irr K} (hx : x.Generic)
    {m : Multiset (Seg K)} (hu : PairwiseUnlinked m) (hs : x.support = expand m) :
    x.blocks = m := by
  rw [blocks_eq_iff]
  apply generic_ext hx ((generic_ofBlocks_iff m).mpr hu)
  rw [hs, support_ofBlocks]

end Irr

lemma PairwiseUnlinked.blocks_ofSupport {m : Multiset (Seg K)} (hu : PairwiseUnlinked m) :
    (Irr.ofSupport (expand m)).blocks = m :=
  (Irr.generic_ofSupport _).blocks_eq hu (Irr.support_ofSupport _)

namespace Seg

lemma ofBlocks_singleton (s : Seg K) : Irr.ofBlocks {s} = s.st :=
  ((Irr.blocks_eq_iff _ _).mp s.blocks_st).symm

lemma dual_st (s : Seg K) :
    s.st.dual = s.dual.st := by
  apply Irr.blocks_injective
  rw [Irr.blocks_dual, blocks_st, blocks_st, Multiset.map_singleton]

lemma conjugate_st (s : Seg K) :
    s.st.conjugate = s.conjugate.st := by
  apply Irr.blocks_injective
  rw [Irr.blocks_conjugate, blocks_st, blocks_st, Multiset.map_singleton]

lemma hermDual_st (s : Seg K) :
    s.st.hermDual = s.hermDual.st := by
  apply Irr.blocks_injective
  rw [Irr.blocks_hermDual, blocks_st, blocks_st, Multiset.map_singleton]

lemma twist_st (s : Seg K) (χ : LocalChar K) :
    s.st.twist χ = (s.twist χ).st := by
  apply Irr.blocks_injective
  rw [Irr.blocks_twist, blocks_st, blocks_st, Multiset.map_singleton]

lemma tempered_st (s : Seg K) : s.st.Tempered ↔ s.exp = 0 := by
  simp [Irr.Tempered, s.blocks_st]

end Seg

namespace Irr

lemma hasBlocks_iff (x : Irr K) (m : Multiset (Seg K)) :
    x.HasBlocks m ↔ x.blocks = m := by
  constructor
  · rintro ⟨l, rfl, hl, h⟩
    exact (x.embeds_induce_st_iff hl).mp h
  · intro hm
    obtain ⟨l, rfl, hl⟩ := Seg.exists_ascending m
    exact ⟨l, rfl, hl, (x.embeds_induce_st_iff hl).mpr hm⟩

lemma hasBlocks (x : Irr K) : x.HasBlocks x.blocks :=
  (hasBlocks_iff _ _).mpr rfl

lemma Tempered.generic {x : Irr K} (hx : x.Tempered) : x.Generic :=
  (generic_iff_unlinked x).mpr (.of_eq_exp 0 hx)

lemma ofBlocks_generic {m : Multiset (Seg K)} (hm : ∀ s ∈ m, s.exp = 0) :
    (ofBlocks m).Generic :=
  ((tempered_ofBlocks_iff _).mpr hm).generic

lemma Generic.tempered {x : Irr K} (hx : x.Generic) {m : Multiset (Seg K)}
    (hs : x.support = expand m) (hm : ∀ s ∈ m, s.exp = 0) :
    x.Tempered := by
  rw [Tempered, hx.blocks_eq (.of_eq_exp 0 hm) hs]
  exact hm

end Irr

end OAI.NumberTheory.Langlands.BZ
