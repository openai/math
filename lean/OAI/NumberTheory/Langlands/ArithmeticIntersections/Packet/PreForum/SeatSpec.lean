module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PreForum.Seat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.StageSlots
public import OAI.NumberTheory.Langlands.CopiesCost

/-!
# Specialization at matched seats
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

namespace PreForum

variable (T : PreForum G ι S) (p : Pack)
variable {i j : ι} {d : ℝ} {s : Strip G} {f : Profile G} {c : Cell G}

theorem cut_atPack (h : S.Height) (g : MP G ι) :
    h.cut (T.slots.atPack p g) = p.width * h (T.slot p g) := by
  rw [Slots.atPack, h.cut_copies, p.card_keys]; rfl

theorem flat_atPack_single (e : i < j) (f : Profile G) :
    (T.gauge j).Flat (T.slots.atPack p (.single i f)) := by
  rw [RawPP.Height.Flat, T.cut_atPack, T.fresh p f e, mul_zero]

private theorem copies_mono {R : PP Mat} {X Y : R.pred Mat.one} (e : X ≤ Y) (K : Finset Key) :
    Cut.copies K X ≤ Cut.copies K Y :=
  sup_eq_right.mp (by rw [← Cut.copies_sup, sup_eq_right.mpr e])

private theorem mono_single (i : ι) {g : Profile G} (e : f ≤ g) :
    T.slots.atPack p (.single i f) ≤ T.slots.atPack p (.single i g) := by
  apply copies_mono
  rw [T.core_slots, ← sup_eq_right, ← T.slot_sup]
  rw [sup_eq_right.mpr (Finsupp.single_le_single.mpr e)]

variable {T p}

theorem SeatEarly.spec (h : T.SeatEarly p s f c d) (e : i < j) (hd : 0 < d) :
    (T.horizon j i c d).cut (T.slots.atPack p (.single i s.profile)) ≤
      (T.horizon j i c d).cut (T.slots.atPack p (.single j f)) := by
  obtain ⟨t, tf, a, gs, gt, m⟩ := h
  refine le_trans ?_ ((T.horizon ..).cut_mono (T.mono_single p j tf))
  rw [Slots.atPack, Slots.atPack, Obs.cut_copies, Obs.cut_copies]
  exact copies_mono (T.early e p s t a le_rfl gs gt c hd m) _

theorem SeatLate.spec (h : T.SeatLate p s f c d) (e : i < j) (hd : 0 < d) :
    (T.horizon j i c d).cut (T.slots.atPack p (.single j s.profile)) ≤
      (T.horizon j i c d).cut (T.slots.atPack p (.single i f)) := by
  obtain ⟨t, tf, a, gs, gt, m⟩ := h
  refine le_trans ?_ ((T.horizon ..).cut_mono (T.mono_single p i tf))
  rw [Slots.atPack, Slots.atPack, Obs.cut_copies, Obs.cut_copies]
  exact copies_mono (T.late e p s t a le_rfl gs gt c hd m) _

end PreForum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
