module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSettings

/-!
# The channel patch

Canonical patch in lab coordinates: union of the sensor and actuator
supports, except scale actuator supports (`GoodScale` doesn't require
placement for these). As soon as the channels are good this patch is
compact, and channel placement is equivalent to inclusion of this
single patch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false
noncomputable section

open Set

variable {ι E : Type} {k : ℕ∞} {d : ℝ} {U V : Set (X 4)}

/-- Patch of a list (ordinary channels). -/
@[expose] public def channelPatch [Zero E] (cs : List (Channel ι E)) :=
  ⋃ c ∈ cs, tsupport c.sensor ∪ tsupport c.act

/-- Patch of all channels, before repetition. -/
@[expose] public protected def Settings.patch (s : Settings) :=
  channelPatch s.gauge ∪ channelPatch s.cap ∪ channelPatch s.constraint ∪
    ⋃ c ∈ s.scale, tsupport c.sensor

private def Core (U : Set (X 4)) (P : Set (X 4) → Prop) :=
  IsCompact U ∧ ∀ V, P V ↔ U ⊆ V

private theorem Core.biUnion {l : List E} {D : E → Set (X 4)}
    {P : Set (X 4) → E → Prop} (h : ∀ c ∈ l, Core (D c) (fun V => P V c)) :
    Core (⋃ c ∈ l, D c) (fun V => ∀ c ∈ l, P V c) :=
  ⟨l.finite_toSet.isCompact_biUnion fun c hc => (h c hc).1, fun V =>
    (forall₂_congr fun c hc => (h c hc).2 V).trans iUnion₂_subset_iff.symm⟩

variable [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem core {cs : List (Channel ι E)} (h : ∀ c ∈ cs, c.Good k U d) :
    Core (channelPatch cs) (fun V => ∀ c ∈ cs, c.Good k V d) := by
  refine .biUnion fun c hc => ?_
  have b := h c hc
  refine ⟨b.sensorCompact.union b.actCompact, fun _ => ?_⟩
  rw [union_subset_iff]
  exact ⟨fun g => ⟨g.sensorSupp, g.actSupp⟩,
    fun e => { b with sensorSupp := e.1, actSupp := e.2 }⟩

namespace Settings.Channels

variable {s : Settings} (h : s.Channels k U d)
include h

private theorem patch : Core s.patch (fun V => s.Channels k V d) := by
  obtain ⟨a, ha⟩ := core h.gauge
  obtain ⟨b, hb⟩ := core h.cap
  obtain ⟨c, hc⟩ := core h.constraint
  have hscale : Core (⋃ c ∈ s.scale, tsupport c.sensor)
      (fun V => ∀ c ∈ s.scale, c.GoodScale k V d) :=
    .biUnion fun c hc =>
      let g := h.scale c hc
      ⟨g.sensorCompact, fun _ =>
        ⟨fun h => h.sensorSupp, fun e => { g with sensorSupp := e }⟩⟩
  refine ⟨((a.union b).union c).union hscale.1, fun V => ?_⟩
  simp only [Settings.patch, union_subset_iff, ← ha, ← hb, ← hc, ← hscale.2]
  exact ⟨fun g => ⟨⟨⟨g.gauge, g.cap⟩, g.constraint⟩, g.scale⟩,
    fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a, c, b, d⟩⟩

public theorem patch_compact : IsCompact s.patch := h.patch.1

public theorem patch_subset : s.patch ⊆ U := (h.patch.2 U).mp h

public theorem of_patch (hv : s.patch ⊆ V) : s.Channels k V d := (h.patch.2 V).mpr hv

public theorem on_patch : s.Channels k s.patch d := h.of_patch Subset.rfl

end Settings.Channels

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
