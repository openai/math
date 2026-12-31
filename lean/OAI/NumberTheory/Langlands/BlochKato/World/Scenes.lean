module

public import OAI.NumberTheory.Langlands.BlochKato.World.Valid
public import OAI.NumberTheory.Langlands.BlochKato.Spines.Hinge
public import OAI.NumberTheory.Langlands.BlochKato.Fresh
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pricing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SatTheory

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SeamsMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SeamsReindex

/-!
# World scenes on fresh slots and on ambient slots

Transfer of the full payload to the strictly earlier slots on the
constant space.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)

variable [Stabilization]

theorem pricedStage : W.stage.Priced :=
  Stabilization.priced W.stage W.full.indisc

theorem sceneStage : W.stage.slots.Scene where
  toSeams := W.pricedStage.seams
  sat := W.full.sat.sat

variable {W} {S : Roll K}

theorem Valid.stagePayload (hv : W.Valid S) (hs : (C.score S k).Sound) :
    Square.Payload W.stage.slots (C.score S k) where
  toScene := W.sceneStage
  tallies := hv.tallies
  sound := hs

variable (W)

theorem seamsSlots : W.slots.Seams := by
  rw [← W.slots.seams_map_iff W.fresh.emb, W.map_slots]
  exact W.pricedStage.seams.reindex Subtype.val_injective

theorem numberSlots : W.slots.number = W.stage.slots.number := by
  rw [← W.slots.number_map W.fresh.emb, W.map_slots]
  exact W.pricedStage.seams.number_reindex Subtype.val_injective

variable [SatTheory]

theorem sceneSlots : W.slots.Scene where
  toSeams := W.seamsSlots
  sat := W.full.sat.const (Set.countable_singleton _)

theorem anchorSlots :
    Spines.Anchor W.slots W.stage.slots Subtype.val W.fresh.emb where
  source := W.sceneSlots
  ambient := W.sceneStage
  inj := Subtype.val_injective
  preserves := W.map_slots

variable {W}

theorem Valid.slotsPayload (hv : W.Valid S) (hs : (C.score S k).Sound) :
    Square.Payload W.slots (C.score S k) where
  toScene := W.sceneSlots
  tallies := by rw [W.numberSlots]; exact hv.tallies
  sound := hs

end OAI.NumberTheory.Langlands.BlochKato.World
