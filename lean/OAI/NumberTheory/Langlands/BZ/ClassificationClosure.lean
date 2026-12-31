module

public import OAI.NumberTheory.Langlands.BZ.Classification
import OAI.NumberTheory.Langlands.BZ.Resolution.Resolve
import OAI.NumberTheory.Langlands.BZ.StringClosure
import OAI.NumberTheory.Langlands.BZ.SegmentMap
import OAI.NumberTheory.Langlands.BZ.LetterBasic
import OAI.NumberTheory.Langlands.BZ.Fusion
import OAI.NumberTheory.Langlands.BZ.ProductList
import OAI.NumberTheory.Langlands.BZ.ProductDual
import OAI.NumberTheory.Langlands.BZ.ProductDiagram
import OAI.NumberTheory.Langlands.BZ.Irr.WhGeneric
import OAI.NumberTheory.Langlands.BZ.OccursBasic
import OAI.RepresentationTheory.Langlands.GK.Closure

/-!
# Closure for Classification
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open RepresentationTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable [StringTheory K]

open Irr Resolution

private lemma reverse [GK.Theory] (x : Irr K) (l : List (Irr K)) :
    x.QuotOf (induce l) ↔ x.Lies l.reverse := by
  rw [quotient_induce_iff,Lies]
  constructor
  · intro h
    have d : x.dual.dual.Lies _ := h.diagram_induce
    change x.Lies _
    simpa only [List.map_map,Function.comp_def,dual_dual,List.map_id'] using d
  · intro h
    have d : x.dual.Lies _ := h.diagram_induce
    change x.dual.Lies _; simpa using d

private lemma rev [GK.Theory] (s : Seg K) : s.st.dual = s.dual.st := by
  apply generic_ext s.generic_st.dual s.dual.generic_st
  rw [support_dual,s.support_st,s.dual.support_st,s.letters_dual]
  simp

private lemma flip (s : Seg K) : s.st.conjugate = s.conjugate.st := by
  apply generic_ext s.generic_st.conjugate s.conjugate.generic_st
  rw [support_conjugate,s.support_st,s.conjugate.support_st,s.letters_conjugate]
  simp

private lemma twist_st (s : Seg K) (χ : LocalChar K) : s.st.twist χ = (s.twist χ).st := by
  apply generic_ext (s.generic_st.twist _) (s.twist χ).generic_st
  rw [support_twist,s.support_st,(s.twist χ).support_st,s.letters_twist]
  simp

private lemma dual_b [GK.Theory] (x : Irr K) : x.dual.blocks = x.blocks.map Seg.dual := by
  obtain ⟨l,e,a,h⟩ := has x
  rw [← e, Multiset.map_coe, ← Multiset.coe_reverse]
  apply (lies (by simpa [List.pairwise_map, List.pairwise_reverse]) _).mp
  have d : x.dual.Lies _ := h.diagram_induce
  simpa [List.map_map,Function.comp_def,rev] using d

private lemma conj_b (x : Irr K) : x.conjugate.blocks = x.blocks.map Seg.conjugate := by
  obtain ⟨l,e,a,h⟩ := has x
  rw [← e,Multiset.map_coe]
  apply (lies (by simpa [List.pairwise_map]) _).mp
  have d : x.conjugate.Lies _ := h.conjugate_induce
  simpa [List.map_map,Function.comp_def,flip] using d

private lemma twist_b (x : Irr K) (χ : LocalChar K) :
    (x.twist χ).blocks = x.blocks.map (fun s => s.twist χ) := by
  obtain ⟨l,e,a,h⟩ := has x
  rw [← e,Multiset.map_coe]
  apply (lies (by simpa [List.pairwise_map]) _).mp
  have d : (x.twist χ).Lies _ := h.twist_induce χ
  simpa [List.map_map,Function.comp_def,twist_st] using d

private lemma concat (m n : Multiset (Seg K)) (u : PairwiseUnlinked (m+n)) :
    fusion {ofBlocks m} {ofBlocks n} = {ofBlocks (m+n)} := by
  obtain ⟨l⟩ := m
  obtain ⟨r⟩ := n
  have h := packet_eq (l := l++r) u
  rw [List.map_append,packet_append,
    packet_eq (u.subset (fun _ k => Multiset.mem_add.mpr (.inl k))),
    packet_eq (u.subset (fun _ k => Multiset.mem_add.mpr (.inr k)))] at h
  exact h

private lemma assemble (K : Type) [NontriviallyNormedField K] [StringTheory K] [GK.Theory] :
    Classification K where
  blocks_ofBlocks := right
  ofBlocks_blocks := left
  embeds_induce_st_iff x _ a := lies a x
  quotOf_induce_st_iff x l a := by
    rw [reverse, ← List.map_reverse, lies (List.pairwise_reverse.mpr a),Multiset.coe_reverse]
  multiplicity_ofBlocks l := by
    classical
    rw [multiplicity_eq_count]
    exact count l
  expand_blocks := expand_eq
  blocks_dual := dual_b
  blocks_conjugate := conj_b
  blocks_hermDual x := by
    simp only [Irr.hermDual,conj_b,dual_b,Multiset.map_map,Function.comp_def,Seg.conjugate_dual]
  blocks_twist := twist_b
  generic_iff_unlinked := Resolution.generic_iff
  blocks_st := st_blocks
  slope_st := st_slope
  embeds_st s := s.lies_st
  quotOf_st s := by
    rw [reverse,List.map_reverse,List.reverse_reverse]
    exact s.lies_st
  induce_st u := constituents_eq_singleton.mp (packet_eq u)
  prodAt_unlinked := by
    intro _ _ a b n π τ u h i j
    have p : constituents (prodAt h π τ) = {ofBlocks ((ofRep π).blocks + (ofRep τ).blocks)} := by
      rw [constituents_prodAt h i.finiteLength j.finiteLength, constituents_irred i, constituents_irred j,
        ← concat _ _ u, left,left]
    obtain ⟨i,e⟩ := constituents_eq_singleton.mp p
    exact ⟨i,by rw [e,right]⟩

public theorem classification : AllClassification := by
  intro K _
  let := stringTheory K
  let := GK.theory
  exact assemble K

end OAI.NumberTheory.Langlands.BZ
