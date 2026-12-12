module

public import OAI.NumberTheory.Transcendence.Geo.SA.ComplexDefs
import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep
import OAI.NumberTheory.Transcendence.Eff.QE
import OAI.NumberTheory.Transcendence.Eff.DNF

/-!
# A preconnected piece
-/

public section
namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Geo Filter Set
-- Good cover pattern as in Listing.Link.
lemma piece {Y : Type} [TopologicalSpace Y] [SACoord Y] [SASpace univ Y] {u : Ultrafilter Y}
    {P : Y → Prop} (sa : SA univ P) (p : ∀ᶠ y in (u : Filter Y), P y) :
    ∃ U, IsPreconnected U ∧ (∀ᶠ y in (u : Filter Y), y ∈ U) ∧ ∀ y ∈ U, P y := by
  -- assembly as in Jacobi.Pure.FG
  have := Effective.EffQE.assemblyStep
  have := Effective.DNF.assemblyStepQE
  have := SATopology.assemblyStep
  have := SASpace.subtype sa
  obtain ⟨n,W,c⟩ := SATopology.exists_good_cover univ (Subtype P)
  have e : ∀ᶠ y in (u : Filter Y), ∃ i, y ∈ Subtype.val '' W i :=
    p.mono fun y hy =>
      let ⟨i,hi⟩ := c.cover ⟨y,hy⟩
      ⟨i,_,hi,rfl⟩
  obtain ⟨i,h⟩ := Ultrafilter.eventually_exists_iff.mp e
  obtain ⟨_,a,ha,_⟩ := h.exists
  have := (c.contractible i ⟨a,ha⟩).space
  have pc : IsPreconnected (W i) := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  refine ⟨_,pc.image _ continuous_subtype_val.continuousOn,h,?_⟩
  rintro _ ⟨y,-,rfl⟩
  exact y.prop

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
