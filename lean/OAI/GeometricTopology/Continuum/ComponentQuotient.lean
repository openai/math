module

public import Mathlib.Topology.Separation.Profinite
public import Mathlib.Topology.Maps.Proper.Basic
import OAI.GeometricTopology.Continuum.ConnectedComponentIn
import Mathlib.Topology.Compactness.Bases

/-!
# The quotient by connected components

If a locally compact, second-countable Hausdorff space has compact components,
its space of components has the same three topological properties, and the
quotient map is proper.
-/

public section

namespace OAI.GeometricTopology.Continuum

open Set _root_.Topology TopologicalSpace ConnectedComponents

lemma components_topology {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    (h : ∀ x : X, IsCompact (connectedComponent x)) :
    IsProperMap ((↑) : X → ConnectedComponents X) ∧
      LocallyCompactSpace (ConnectedComponents X) ∧ T2Space (ConnectedComponents X) ∧
      SecondCountableTopology (ConnectedComponents X) := by
  let q := mk (α := X)
  have hq : IsQuotientMap q := isQuotientMap_coe
  have fibers (y) : IsCompact (q ⁻¹' {y}) := by
    obtain ⟨x, rfl⟩ := hq.surjective y
    rw [connectedComponents_preimage_singleton]
    exact h x
  -- Around each component we have arbitrarily small compact clopen pockets.
  let b := {V | IsClopen V ∧ IsCompact (q ⁻¹' V)}
  have pocket (y) {U : Set X} (hU : IsOpen U) (hy : q ⁻¹' {y} ⊆ U) :
      ∃ V ∈ b, y ∈ V ∧ q ⁻¹' V ⊆ U := by
    obtain ⟨x, rfl⟩ := hq.surjective y
    rw [connectedComponents_preimage_singleton] at hy
    obtain ⟨K, hc, hk, hku⟩ := exists_compact_between (h x) hU hy
    have hx := interior_subset (hk mem_connectedComponent)
    obtain ⟨W, ho, hxw, hw, hwc⟩ := component_pocket hc hx isOpen_interior
      ((isPreconnected_connectedComponentIn.subset_connectedComponent
        (mem_connectedComponentIn hx)).trans hk)
    have hwk := hw.trans interior_subset
    rw [inter_eq_self_of_subset_right hwk] at hwc
    have cl : IsClopen W := ⟨hwc.isClosed, ho⟩
    have sat : q ⁻¹' (q '' W) = W := by
      refine subset_antisymm ?_ (subset_preimage_image _ _)
      rintro z ⟨w, hw, eq⟩
      exact cl.connectedComponent_subset hw (coe_eq_coe'.mp eq.symm)
    refine ⟨q '' W, ⟨?_, sat.symm ▸ hwc⟩, ⟨x, hxw, rfl⟩, ?_⟩
    · rwa [← hq.isClopen_preimage, sat]
    · rw [sat]
      exact hwk.trans hku
  have hb : IsTopologicalBasis b := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun V hV => hV.1.isOpen) ?_
    intro y U hy hU
    obtain ⟨V, hv, hyv, hs⟩ := pocket y (hU.preimage hq.continuous)
      (preimage_mono (singleton_subset_iff.mpr hy))
    exact ⟨V, hv, hyv, hq.surjective.preimage_subset_preimage_iff.mp hs⟩
  refine ⟨?_, ⟨?_⟩, ⟨?_⟩, hb.secondCountableTopology ?_⟩
  · refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
      ⟨hq.continuous, isClosedMap_iff_kernImage.mpr ?_, fibers⟩
    intro U hU
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨V, hv, hyv, hs⟩ := pocket y hU hy
    exact Filter.mem_of_superset (hv.1.isOpen.mem_nhds hyv) (subset_kernImage_iff.mpr hs)
  · intro y U hU
    obtain ⟨V, hv, hyv, hs⟩ := hb.mem_nhds_iff.mp hU
    refine ⟨V, hv.1.isOpen.mem_nhds hyv, hs, ?_⟩
    rw [← image_preimage_eq V hq.surjective]
    exact hv.2.image hq.continuous
  · intro y z hn
    have hz := hq.isClosed_preimage.mp (fibers z).isClosed
    obtain ⟨V, hv, hyv, hs⟩ := hb.exists_subset_of_mem_open (a := y) hn hz.isOpen_compl
    exact ⟨V, Vᶜ, hv.1.isOpen, hv.1.compl.isOpen, hyv, fun he => hs he rfl, disjoint_compl_right⟩
  · let cover (s : Finset (countableBasis X)) := q '' (s : Set (countableBasis X)).sUnion
    apply (countable_range cover).mono
    intro V hv
    obtain ⟨s, hs⟩ := eq_sUnion_finset_of_isTopologicalBasis_of_isCompact_open
      _ (isBasis_countableBasis X) _ hv.2 (hv.1.isOpen.preimage hq.continuous)
    exact ⟨s, (congrArg (q '' ·) hs.symm).trans (image_preimage_eq V hq.surjective)⟩

end OAI.GeometricTopology.Continuum
