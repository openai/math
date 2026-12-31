module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Axis
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stock
public import OAI.NumberTheory.Langlands.BranchPlay
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Punctual
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

/-!
# Full-twin-palette year station

This plot is throughout on the fixed `b.union` palette (both orientations).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open LatticeModifications Clearance Stereo Supply Latitude Mountain

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  (b : Spark g) (ι : Bool)

open Emission

variable {L : Ac.{0}} [Tensor L]
  (G : GGov g L)
  {I J : Type} {U : UFrame I} {V : UFrame J}


open Travel

abbrev patch : (G.script.theme I).Patch := G.workPatch b b.union

/-- The same plot for either orientation. Also Mountain.plot at band top. -/
abbrev floor (U : UFrame I) : Plot U (G.script.theme I).Records b.union :=
  (patch b G).plot U b.union

abbrev Here (d : Deck U) (m) := (floor b G U).Station d m

abbrev Rise (d : Deck U) (m e n) := (floor b G U).Inc d m e n

lemma union_ne : b.union.Nonempty := b.nonempty.mono (sub_union b false)

abbrev Node (U : UFrame I) := Plot.Point U (G.script.theme I).Records

abbrev Stem (i : Node G U) := (floor b G U).Apt i

variable {b G}

lemma Stem.works {i : Node G U} (h : Stem b G i) :
    G.Works (side b ι) b.union (i.stop b.union) :=
  Realm.apt_plot ⟨sub_union b ι, le_rfl⟩ h

namespace Here

variable {d : Deck U} {m} (h : Here b G d m)
include h

lemma ok : (patch b G).OK d m := h.works

lemma under : d.Under b.union :=
  ⟨h.valid, h.nonempty, fun a ha => (h.shape a ha).symm ▸ union_ne b,
    fun a ha => (h.shape a ha).le⟩

lemma ci : U.CI := by
  obtain ⟨a, ha⟩ := h.nonempty
  exact Tempo.Valid.ci (h.time a ha)

end Here

lemma Here.play {d : Deck U} {m} (h : Here b G d m) (r : U.Playback V) :
    Here b G (d.play r) (fun j => m (r.r j)) := by
  have mem : ∀ c, c ∈ d.play r ↔ ∃ a ∈ d, a.play r = c := fun _ => Deck.mem_play _
  refine ⟨⟨h.valid.play r, ?_, ?_, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := (mem c).mp hc
    exact Tempo.Valid.play r (h.time a ha)
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := (mem c).mp hc
    exact h.shape a ha
  · obtain ⟨a, ha⟩ := h.nonempty
    exact ⟨a.play r, (mem _).mpr ⟨a, ha, rfl⟩⟩
  · exact (Theme.Patch.ok_reindex r.r (h.valid.sync_play r)).mp h.ok

abbrev nodePlay (i : Node G U) (r : U.Playback V) : Node G V :=
  ⟨i.tempo.play r, i.name, fun j => i.data (r.r j)⟩

lemma Stem.play {i : Node G U} (h : Stem b G i) (r : U.Playback V) :
    Stem b G (nodePlay i r) := by
  have H := Here.play h r
  rw [Deck.play_singleton] at H
  exact H

end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
