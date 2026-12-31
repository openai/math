module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.Probe.CoinUpper
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.ParentSeat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinTest
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleJoin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps

/-!
# A triangle covers probes by inner Darboux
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

theorem slot_gap_le (T : Forum G ι S) (q : Pack) (j : ι) {f g : Profile G} (e : g ≤ f) :
    (T.slots.atPack q (.single j f)).gap (T.slots.atPack q (.single j g)) ≤ f.mass - g.mass := by
  rw [Cut.gap, inf_eq_right.mpr (T.mono_atPack q (Finsupp.single_le_single.mpr e)),
    T.slotMDS.rk_atPack, T.slotMDS.rk_atPack, MP.mass_single, MP.mass_single]
  have k := Profile.mass_le_mass e
  rcases le_total q.size g.mass with h|h
  · rw [min_eq_left h, min_eq_left (h.trans k), sub_self]; exact sub_nonneg.mpr k
  · rw [min_eq_right h]; exact sub_le_sub (min_le_right ..) le_rfl

namespace Probe

variable {T : Forum G ι S} {j : ι} {p : Pack} {z : TimeGroup G} (P : Probe T j p z)
variable [SecondCountableTopology G] [T2Space G]

theorem covers_parent {q : Pack} (w : p.wire ≠ q.wire) {f : Profile G} (hf : f.Jordan) :
    P.Covers (T.slots.atPack q (.single j f)) (T.slots.tri p.chart q.chart (f.right z⁻¹)) := by
  let D := T.slots.tri p.chart q.chart (f.right z⁻¹)
  have pair : T.slots.Pair p.chart q.chart := ⟨T.slotMDS, T.mobile, w⟩
  have pack := pair.rect_join_right (r := fun X => X ≤ D)
    (by rw [T.base_parent]; exact bot_le) (fun a b => sup_le a b)
  intro ε he
  obtain ⟨B, le, m, k⟩ := exists_pack_test hf z he
  filter_upwards [k, P.x_mass] with s test ms
  have rect : P.X s ⊗ᵤ T.slots.atPack q (.single j B.profile) ≤ D := by
    rw [X, PreForum.seat, ← T.rect_parent]
    exact (pack _).pack B fun i => T.slots.tile_le_tri _ _ j (test i)
  have a := T.mobile.apart_atPack q (apart_wire_wire.mpr w)
  refine (Cut.gap_mono le_rfl rect).trans ?_
  rw [(P.x s).tensor_gap (a _) (a _), ms, zero_add, mul_comm ε]
  exact mul_le_mul_of_nonneg_left
    ((T.slot_gap_le q j le).trans (by linarith only [m])) s.mass_pos.le

end Probe
end Forum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
