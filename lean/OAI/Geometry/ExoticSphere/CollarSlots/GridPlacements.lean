import OAI.Geometry.ExoticSphere.CollarSlots.PlacementWords
import OAI.Geometry.ExoticSphere.SlotAction.PlacementSquare

/-!
The placement of each vertex and slot agrees with the ambient grid.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CollarSlots

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Incidence
open Decomposition SlotAction

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}

open SlotAction.GluingSquare

namespace SlotAtlas
variable (W : SlotAtlas O)

lemma realizesSlot_vertex {b} (i : live b) {s} (hs : Incident i s) :
    W.RealizesSlot (.vertex i) (.ambient b) s s 1 id (W.vertexEmb b i i.prop) := by
  have live' {j} (h : j = i.val) : j ∈ live b := h.symm ▸ i.prop
  refine ⟨⟨hs, trivial, .refl, (fun _ hw => vertex_aperture i.prop hs hw),
    fun _ => ⟨rfl, rfl⟩,
    fun h => ⟨live' h, .rfl⟩, fun h => ⟨live' h, .rfl⟩⟩,
    fun hc => (W.pointLabel_vertex ..).trans hc, fun ht => ?_⟩
  rw [TorusMatrix.one_act]
  exact (W.pointLabel_vertex ..).trans ht

lemma realizesSlot_slot (b s) :
    W.RealizesSlot .band (.ambient b) 0 s 1 id (W.slotEmb b s) := by
  refine W.realizesSlot_torusCylinder
    (.torusCylinder (show s ∈ SlotAction.slots (.ambient b) from trivial) .refl (fun _ hw => slot_aperture _ _ hw)) ?_
  intro z w
  rw [TorusMatrix.one_act]
  exact W.pointLabel_slot ..

lemma realized_weave (b : Bool) :
    W.Realized (Vertices' b) (.ambient b) (glueVertices b)
      (fun i => W.vertexEmb b i i.prop) :=
  W.orderedPlacements_cloth b

lemma realized_joint (b s) :
    W.Realized (GluingSquare.atom .band) (.ambient b) (bandInclusion b s)
      (fun _ => W.slotEmb b s) := by
  refine ⟨fun _ _ => id, ?_, ?_⟩
  · intro i r t h
    rw [slotWord_bandInclusion] at h
    split at h
    · obtain rfl : r = s := by assumption
      obtain rfl := (Prod.mk.inj (List.mem_singleton.mp h)).2
      exact W.realizesSlot_slot ..
    · cases h
  intro r
  rw [slotWord_bandInclusion]; split <;> simp

lemma realized_pier (b) (i : live b) :
    W.Realized (GluingSquare.atom (SlotAction.vertex i)) (.ambient b) (vertexInclusion b i)
      (fun _ => W.vertexEmb b i i.prop) := by
  refine ⟨fun _ _ => id, ?_, ?_⟩
  · intro j r t h
    rw [slotWord_vertexInclusion] at h
    split at h
    · obtain rfl := (Prod.mk.inj (List.mem_singleton.mp h)).2
      exact W.realizesSlot_vertex i (by assumption)
    · cases h
  intro r
  rw [slotWord_vertexInclusion]; split <;> simp

lemma realized_restore :
    W.Realized (Ambient false) (.ambient true) restore (fun _ => O.inclusion) :=
  W.orderedPlacements_restore

private lemma west_bound {s w} (hw : w ∈ slotInterval (.vertex (lo s)) s) :
    w < -1 := by simpa [right,port] using hw.2

private lemma east_bound {s w} (hw : w ∈ slotInterval (.vertex (hi s)) s) :
    1 < w := by simpa [CollarSlots.left,port,(lo_lt s).ne] using hw.1

/-- Vertex placements together with one slot. -/
def insert {b} (a : SlotAction.Incidence b) : Placements (VerticesWithBand' b) (.ambient b) O
  | .inl i => W.vertexEmb b i i.prop
  | .inr _ => W.slotEmb b a.s

lemma realized_insertBand {b} (a : SlotAction.Incidence b) :
    W.Realized (VerticesWithBand' b) (.ambient b) (insertBand a) (W.insert a) := by
  refine ⟨fun _ _ => id, ?_, ?_⟩
  · intro j s t h
    rw [slotWord_insertBand, List.mem_cons, List.mem_append] at h
    rcases h with eq|h|h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact W.realizesSlot_vertex (lower b s) (.inl rfl)
    · split at h
      · obtain rfl : s = a.s := by assumption
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        exact W.realizesSlot_slot ..
      · cases h
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact W.realizesSlot_vertex (SlotAction.upper b s ‹_›) (.inr rfl)
    · cases h
  intro s
  rw [slotWord_insertBand, List.pairwise_cons, List.pairwise_append]
  refine ⟨?_, by split <;> simp, by split <;> simp, ?_⟩
  · intro j h
    rcases List.mem_append.mp h with h|h
    · split at h
      · obtain rfl := List.mem_singleton.mp h
        exact fun _ hv _ hw => (west_bound (s := s) hv).trans hw.1
      · cases h
    split at h
    · obtain rfl := List.mem_singleton.mp h
      exact fun _ hv _ hw => (west_bound (s := s) hv).trans
        (lt_trans (by norm_num) (east_bound (s := s) hw))
    · cases h

  intro i h j k
  split at h
  · obtain rfl := List.mem_singleton.mp h
    split at k
    · obtain rfl := List.mem_singleton.mp k
      exact fun _ hv _ hw => lt_trans hv.2 (east_bound (s := s) hw)
    · cases k
  · cases h

end SlotAtlas
end CollarSlots

end

end OAI.Geometry.ExoticSphere
