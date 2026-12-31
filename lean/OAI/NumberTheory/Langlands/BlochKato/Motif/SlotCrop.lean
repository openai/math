module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.SlotCap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutPocket
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport

/-!
# Cropping away from active epoch
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Motif

open ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {J : Type} {S : Space}

variable {A : Slots G J S} (k : J) (P : Chart G J)
  (h : A.MDS) (m : A.Mobile) {M : Motif G (Cut S)}
include h m

theorem slot_crop (b : M.Partition) (d : ∀ i j, Apart P ((M.lane i).mark j))
    {f : MP G J} (n : ∀ g, Disjoint f (.single k g)) :
    M.slot A k (P.cut f) = M.slot A k P ⊔ A.slot P f := by
  have t i j := (b i).le_unit j
  have a i j := m.apart_slot (d i j).symm
  apply eq_of_forall_ge_iff
  intro x
  rw [sup_le_iff, slot_le_iff, slot_le_iff, Slots.lo_cut]
  constructor
  · rintro ⟨l,g⟩
    refine ⟨⟨(h.has_slot ..).1.trans l, fun i j => ?_⟩, l⟩
    apply le_trans _ (g i j)
    rw [Slots.slot_cut, h.slot_add _ (n _)]
    exact Cut.tensor_mono le_sup_right le_rfl
  · rintro ⟨⟨_,g⟩,l⟩
    refine ⟨l, fun i j => ?_⟩
    rw [Slots.slot_cut, h.slot_add _ (n _), Cut.sup_tensor (Cut.bare_unit.of_le (t i j))
      (a i j _) (a i j _)]
    exact sup_le ((Cut.tensor_le_of_le_unit (t i j) _).trans l) (g i j)

end Motif
end OAI.NumberTheory.Langlands.BlochKato
