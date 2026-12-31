module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Separation.Profinite

/-!
# Shrinking around a component

The connected component of a point in a compact Hausdorff space is the
intersection of its clopen neighborhoods. Compactness lets us shrink any open
neighborhood of the component to one that is clopen relative to the compact set.
-/

public section

namespace OAI.GeometricTopology.Continuum

open Set _root_.Topology

variable {X : Type*} [TopologicalSpace X] {s : Set X} {x : X}

lemma component_rel_closed :
    s ∩ closure (connectedComponentIn s x) ⊆ connectedComponentIn s x := by
  by_cases hx : x ∈ s
  · exact (isPreconnected_connectedComponentIn.subset_closure
      (subset_inter (connectedComponentIn_subset s x) subset_closure)
      inter_subset_right).subset_connectedComponentIn
        ⟨hx, subset_closure (mem_connectedComponentIn hx)⟩ inter_subset_left
  · simp [connectedComponentIn_eq_empty hx]

lemma component_closed (hs : IsClosed s) : IsClosed (connectedComponentIn s x) :=
  isClosed_of_closure_subset fun _ h =>
    component_rel_closed ⟨closure_minimal (connectedComponentIn_subset s x) hs h, h⟩

lemma component_frontier [LocallyConnectedSpace X] :
    frontier (connectedComponentIn s x) ⊆ frontier s := by
  rintro y ⟨hy, hy'⟩
  refine ⟨closure_mono (connectedComponentIn_subset s x) hy, fun h => hy' ?_⟩
  rw [connectedComponentIn_eq (component_rel_closed ⟨interior_subset h, hy⟩),
    mem_interior_iff_mem_nhds]
  exact connectedComponentIn_mem_nhds (mem_interior_iff_mem_nhds.mp h)

variable [T2Space X]

lemma component_compact (hs : IsCompact s) : IsCompact (connectedComponentIn s x) :=
  hs.of_isClosed_subset (component_closed hs.isClosed) (connectedComponentIn_subset _ _)

private lemma pocket_aux [CompactSpace X] (ho : IsOpen s) (h : connectedComponent x ⊆ s) :
    ∃ t : Set X, IsClopen t ∧ x ∈ t ∧ t ⊆ s := by
  let q := ConnectedComponents.mk (α := X)
  have hq : Continuous q := ConnectedComponents.continuous_coe
  have hx : q x ∈ (q '' sᶜ)ᶜ := by
    rintro ⟨y, hy, hyx⟩
    exact hy (h (ConnectedComponents.coe_eq_coe'.mp hyx))
  obtain ⟨v, hv, hxv, hsub⟩ := compact_exists_isClopen_in_isOpen
    (hq.isClosedMap _ ho.isClosed_compl).isOpen_compl hx
  exact ⟨_, hv.preimage hq, hxv, fun y hy => by_contra fun hn => hsub hy ⟨y, hn, rfl⟩⟩

/-- Clopen shrink inside a compact set around a component. -/
lemma component_pocket (hs : IsCompact s) (hx : x ∈ s)
    {U : Set X} (ho : IsOpen U) (h : connectedComponentIn s x ⊆ U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsCompact (s ∩ V) := by
  have := isCompact_iff_compactSpace.mp hs
  rw [connectedComponentIn_eq_image hx, image_subset_iff] at h
  obtain ⟨t, ht, hxt, ht'⟩ := pocket_aux (ho.preimage continuous_subtype_val) h
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp ht.isOpen
  refine ⟨_, hV.inter ho, ⟨hxt, ht' hxt⟩, inter_subset_right, ?_⟩
  rw [← Subtype.image_preimage_coe, preimage_inter,
    inter_eq_self_of_subset_left ht']
  exact ht.isClosed.isCompact.image continuous_subtype_val

end OAI.GeometricTopology.Continuum
