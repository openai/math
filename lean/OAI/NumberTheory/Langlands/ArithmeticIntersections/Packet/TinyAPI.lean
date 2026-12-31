module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Energization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.StageSlots
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotView
public import OAI.NumberTheory.Langlands.PacketSat

/-!
# Tiny finite-height slots
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

/-- Manifold-energy conclusion's local finiteness input, without additional hypotheses. -/
class TinyBumps : Prop where
  exists_tiny
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] {S : Space} (T : Stage G ℝ S) (hi : T.Indisc)
    {h : ℝ → Profile G → ℝ≥0∞} {E} (he : T.Energized h E) :
    HasTinyBumps E

/-- Recovery qualitative form (`stabilization:recovery`). -/
class SlotRecovery : Prop where
  recover
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] {S : Space} (T : Stage G ℝ S) (hi : T.Indisc)
    (hs : GaugeSat S (range T.gauge)) {i : ℝ} {p q : Pack} (hpq : p.wire ≠ q.wire)
    {V : Profile G} (hd : V.mass < q.size) (he : V.mass < p.size - q.size)
    {X : Cut S} (hx : X ≤ T.slots.atPack p (.single i V))
    (hr : 0 < X.rk) (hf : (T.gauge i).cut X ≠ ∞) :
    ∃ Y : Profile G, Y ≤ V ∧ 0 < Y.mass ∧
      (T.gauge i).cut (T.slots.atPack q (.single i Y)) ≠ ∞

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
