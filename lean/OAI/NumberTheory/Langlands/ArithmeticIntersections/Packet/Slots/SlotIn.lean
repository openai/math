module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cylinder

/-!
# Cylinder slots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]

lemma has_slotIn {S : PP Mat} (A : Slots G ι S) (P : Chart G ι) (I : Ivl S) (X) :
    (A.obj P ⊗ᵥ I).Has (A.slotIn P I X) :=
  ⟨le_sup_right,sup_le (Cut.tensor_mono (A.slot_le ..) le_rfl) (A.obj P ⊗ᵥ I).le⟩

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : RankPP Mat} {A : Slots G ι S}

namespace MDS

variable (h : A.MDS) (P : Chart G ι) (I : Ivl S)
include h

lemma slotIn_eq (X) : A.slotIn P I X = (A.obj (P.cut X) ⊗ᵥ I).lo := by
  change _ ⊔ (_ ⊔ _) = _
  rw [← sup_assoc, sup_of_le_left (Cut.tensor_mono (h.has_slot ..).1 le_rfl)]
  rfl

lemma slotIn_mono : Monotone (A.slotIn P I) :=
  fun _ _ e => sup_le_sup_right (Cut.tensor_mono (h.slot_mono _ e) le_rfl) _

lemma slotIn_zero : A.slotIn P I 0 = (A.obj P ⊗ᵥ I).lo := by
  rw [h.slotIn_eq,P.cut_zero]

lemma slotIn_cut (X Y) : A.slotIn (P.cut X) I Y = A.slotIn P I (X+Y) := by
  rw [h.slotIn_eq,h.slotIn_eq,P.cut_cut]

end MDS
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
