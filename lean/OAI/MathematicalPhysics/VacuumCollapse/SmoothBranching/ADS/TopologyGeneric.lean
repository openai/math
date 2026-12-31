module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineStatement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TopologyBase

/-!
# Category consequence of visible collapse at fixed charges

Immediately after Theorem “Visible collapse at fixed charges”:
future smooth inextendibility cannot be residual in any open neighborhood
of empty AdS, on compatible data with the geometric topology.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set Geo
open scoped ContDiff

/-- A smooth future extension, even as marked reflecting spacetime.
Exhibited in some representation of the greatest reflecting development. -/
def Geo.Datum.HasCrossing (d : Datum) : Prop :=
  ∃ X : Universe, X.MG ∧ X.data = d.data ∧
    ∃ D : Set X.M, X.W.Good ∞ D ∧ IsConnected D ∧ X.h.StronglyCausal D ∧
      X.U ⊆ D ∧ X.h.PastSet D X.U ∧ (interior D \ X.U).Nonempty ∧
      ∃ H l t, X.g.Cross (interior D) X.phys H X.baseSlice l t

/-- Every open neighborhood of empty AdS contains a nonempty open set of data with
a smooth future extension; not having such extensions can't be residual. -/
def NonResidual : Prop :=
  ∃ empty : Datum, empty.data = Rep.data bg ∧ ∀ O : Set Datum, IsOpen O → empty ∈ O →
    (∃ S ⊆ O, IsOpen S ∧ S.Nonempty ∧ ∀ d ∈ S, d.HasCrossing) ∧
    {x : O | ¬ x.val.HasCrossing} ∉ residual O

private lemma crossing {d : Datum} {X : Universe} {r : Runaway X} {k : ℕ}
    (mg : X.MG) (hd : X.data = d.data) (h : r.IsCollapse k) :
    d.HasCrossing := by
  obtain ⟨_, _, h⟩ := h
  have b := h.smaller
  obtain ⟨_, _, c⟩ := h.observers.typical.nonempty
  refine ⟨X, mg, hd, r.S, b.wall, b.connected, b.strong, b.subset, b.past,
    ⟨_, c.lives.pos_mem, ?_⟩, _, _, _, c⟩
  intro hm
  apply c.outside
  rw [Universe.phys, mem_interior_iff_mem_nhds]
  have hm' := mg.isOpen.mem _ hm
  rwa [nhdsWithin_eq_nhds.2 (mem_of_superset (mem_interior_iff_mem_nhds.mp c.lives.pos_mem)
    b.wall.isOpen.subset)] at hm'

theorem Results.not_generic (h : Results) (top : GeoTopologyAPI) :
    NonResidual := by
  have := top.topology
  have := top.baire
  let empty : Datum := ⟨Rep.data bg, TopologyTheory.of_marked
    ⟨h.marking.empty.spacelike, h.marking.empty.solution⟩⟩
  refine ⟨empty, rfl, fun O hO h₀ => ?_⟩
  have heq : Datum.data ⁻¹' (Datum.data '' O) = O :=
    preimage_image_eq _ (fun _ _ h => Datum.ext h)
  have ho : IData.Open (Datum.data '' O) :=
    (TopologyTheory.open_iff _).mpr
      ⟨by rintro _ ⟨d, _, rfl⟩; exact d.admissible, heq.symm ▸ hO⟩
  have hsmall := h.marking.shrink _ ho ⟨empty, h₀, rfl⟩
  obtain ⟨R, _, _, _, _, good, _, _, often, _⟩ := h.example_singular 100 le_rfl
  obtain ⟨n, hn, hn'⟩ := (often.and ((tendsto_add_atTop_nat 1).eventually hsmall)).exists
  have small := (hn' (R n) (good n)).2
  obtain ⟨_, _, U, hU, ⟨d', hd', _⟩, all⟩ := hn
  let S := Datum.data ⁻¹' U
  have hS : IsOpen S := ((TopologyTheory.open_iff U).mp hU).2
  have hall (d : Datum) (hd : d ∈ S) : d ∈ O ∧ d.HasCrossing := by
    obtain ⟨X, eq, comp, _, _, hw, _⟩ := all d.data hd
    have sm := small X comp
    obtain ⟨_, fit⟩ := comp
    refine ⟨?_, crossing fit.mg eq hw.1⟩
    rw [← heq, mem_preimage, ← eq]
    exact sm
  have ne : S.Nonempty := ⟨⟨d', hU.admissible d' hd'⟩, hd'⟩
  refine ⟨⟨S, fun d hd => (hall d hd).1, hS, ne, fun d hd => (hall d hd).2⟩, fun res => ?_⟩
  have := hO.baireSpace
  obtain ⟨d, hd⟩ := ne
  obtain ⟨x, hx, hx'⟩ := (dense_of_mem_residual res).inter_open_nonempty _
    (hS.preimage continuous_subtype_val) ⟨⟨d, (hall d hd).1⟩, hd⟩
  exact hx' (hall _ hx).2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
