module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.Wall
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.ParentSeat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PreForum.SeatSpec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PreForum.ColumnSeats

/-!
# Corectangular wall through two depths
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

/-- Kernel ambient for cuts X, Y. -/
abbrev back (X Y : MP G ι) := (T.slots.box (p.chart.cut X) (q.chart.cut Y)).lo

theorem back_eq (X Y) :
    T.back p q X Y =
      (T.slots.atPack p X ⊗ᵤ Cut.axis q.keys) ⊔ (Cut.axis p.keys ⊗ᵤ T.slots.atPack q Y) := by
  rw [back, Slots.box_cut_lo, Slots.slot_chart, Slots.slot_chart]
  rfl

variable {T p q} {s t : Strip G} {X Y : MP G ι} {c : Cell G} {d : ℝ} {i j : ι}

private theorem specialize_one (e : i < j) (hd : 0 ≤ d)
    (h : 0 < d → T.SeatLate p s (X i) c d) :
    (T.horizon j i c d).cut (T.seat p j s) ≤
      (T.horizon j i c d).cut (T.slots.atPack p X) := by
  rcases hd.eq_or_lt with k | k
  · subst d
    rw [← (T.horizon ..).cutGap_zero_iff]
    apply le_antisymm _ ((T.horizon ..).cutGap_nonneg ..)
    refine ((T.horizon ..).cutGap_le ..).trans ?_
    rw [T.scale e c le_rfl, mul_zero, zero_mul]
  exact ((h k).spec e k).trans ((T.horizon ..).cut_mono
    (T.mono_atPack p (Finsupp.single_le_iff.mpr le_rfl)))

/-- If the two factors specialize into their respective cuts at respective depths,
then the pulse specializes into the back at the sum depth. -/
theorem specialize_both (w : p.wire ≠ q.wire) (e : i < j)
    (h : T.SeatPair p q s t (X i) (Y i) c d) :
    (T.horizon j i c d).cut (T.pulse p q j s t) ≤
      (T.horizon j i c d).cut (T.back p q X Y) := by
  obtain ⟨a, b, ha, hb, rfl, ma, mb⟩ := h
  let U := T.horizon j i c a
  let V := T.horizon j i c b
  let W := T.horizon j i c (a + b)
  let L := T.slots.atPack p X ⊗ᵤ T.seat q j t
  let R := Cut.axis p.keys ⊗ᵤ T.slots.atPack q Y
  let D := Cut.axis p.keys ⊗ᵤ T.seat q j t
  let H := T.pulse p q j s t
  have sep := T.mobile.apart_atPack q (apart_wire_wire.mpr w)
  have left : U.cutGap H L = 0 := by
    have k : U.Rect := T.rect e c ha
    apply U.cutGap_zero_iff.mpr
    unfold H pulse L PreForum.seat
    rw [(T.mobile.upright ..).spec (sep _) k, (T.mobile.upright ..).spec (sep _) k]
    exact Cut.tensor_mono (specialize_one (X := X) e ha ma) le_rfl
  have right : V.cutGap (H ⊔ L) R = 0 := by
    have k : V.Rect := T.rect e c hb
    apply V.cutGap_zero_iff.mpr
    have le : H ⊔ L ≤ D := sup_le
      (Cut.tensor_mono (T.slots.atPack_le ..) le_rfl) (Cut.tensor_mono (T.slots.atPack_le ..) le_rfl)
    refine (V.cut_mono le).trans ?_
    unfold D R PreForum.seat
    rw [(Upright.axis p).spec (sep _) k, (Upright.axis p).spec (sep _) k]
    exact Cut.tensor_mono le_rfl (specialize_one (X := Y) e hb mb)
  have joint : W.cutGap H (L ⊔ R) ≤ U.cutGap H L + V.cutGap (H ⊔ L) R :=
    RankPP.Window.Depth.cut (T.depth e c ha hb) ..
  rw [left, right, zero_add] at joint
  refine (W.cutGap_zero_iff.mp (joint.antisymm (W.cutGap_nonneg ..))).trans (W.cut_mono ?_)
  rw [back_eq]
  exact sup_le_sup (Cut.tensor_mono le_rfl (T.slots.atPack_le ..)) le_rfl

end Forum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
