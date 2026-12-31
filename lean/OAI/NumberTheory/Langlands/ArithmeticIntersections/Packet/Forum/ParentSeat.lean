module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Upright
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleBasic

/-!
# Parent tiles at a forum
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

namespace Forum

variable (T : Forum G ι S) (p q : Pack)

theorem base_parent :
    (T.slots.box p.chart q.chart).lo = ⊥ := by
  rw [Slots.box, T.slotMDS.obj_chart, T.slotMDS.obj_chart]
  simp [Ivl.tensor_lo]

theorem rect_parent (X Y) :
    T.slots.rect p.chart q.chart X Y = T.slots.atPack p X ⊗ᵤ T.slots.atPack q Y := by
  rw [Slots.rect, Ivl.rect, Slots.slot_chart, Slots.slot_chart]
  change _ ⊔ (T.slots.box _ _).lo = _
  rw [T.base_parent, sup_bot_eq]

theorem tile_parent (i : ι) (s t : Strip G) :
    T.slots.tile p.chart q.chart i s t = T.seat p i s ⊗ᵤ T.seat q i t :=
  T.rect_parent ..

end Forum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
