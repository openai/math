module

public import Mathlib.Topology.Connected.LocallyConnected
public import OAI.NumberTheory.Langlands.AG.NoetherianDefs
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-!
# Local connectedness on locally Noetherian schemes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG

set_option autoImplicit false
open Topology Filter Set

/-- The connected component contains a neighborhood: it contains each
irreducible component passing through the point. -/
private lemma component_nhd {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.NoetherianSpace α] (x : α) :
    connectedComponent x ∈ 𝓝 x := by
  have h : (irreducibleComponents α).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  suffices ∀ᶠ y in 𝓝 x, ∀ Z ∈ irreducibleComponents α, y ∈ Z → x ∈ Z by
    filter_upwards [this] with y hy
    obtain ⟨Z,hZ,hy'⟩ := show y ∈ ⋃₀ irreducibleComponents α from by
      rw [sUnion_irreducibleComponents]; trivial
    exact hZ.1.isConnected.isPreconnected.subset_connectedComponent (hy Z hZ hy') hy'
  rw [eventually_all_finite h]
  intro Z hZ
  by_cases hx : x ∈ Z
  · exact Eventually.of_forall (fun _ _ => hx)
  · have hz := (isClosed_of_mem_irreducibleComponents Z hZ).isOpen_compl
    filter_upwards [hz.mem_nhds hx]
    exact fun _ a b => (a b).elim

instance {k : Type} [CommRing k] {X : Space k} [LocNoetherianScheme X] :
    LocallyConnectedSpace X.Pt := by
  refine locallyConnectedSpace_iff_connected_subsets.mpr fun p U h => ?_
  obtain ⟨_,s,o,hp⟩ := mem_nhds_iff.mp h
  obtain ⟨A,x,hx,hp',r⟩ := IsScheme.exists_chart_subset o hp
  let c : Chart X := ⟨A,x,hx⟩
  have hp'' : p ∈ c.range := hp'
  have r' : c.range ⊆ U := r.trans s
  rw [← c.range_ptMap] at hp'' r'
  obtain ⟨q,rfl⟩ := hp''
  have := c.isChart.isNoetherianRing
  exact ⟨_, c.openImm.pt.isOpenMap.image_mem_nhds (component_nhd q),
    isPreconnected_connectedComponent.image _ c.openImm.pt.continuous.continuousOn,
    (image_subset_range ..).trans r'⟩

end OAI.NumberTheory.Langlands.AG
