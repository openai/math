module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotView
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutTensor

/-!
# Cylinder slots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {S : PP Mat}

/-- Extended subobject in the tensor product interval. -/
abbrev Ivl.cyl (I J : Ivl S) (X : Cut S) : Cut S := I.rect J X J.hi

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]

/-- Slot in the tensor product with a passive interval. -/
abbrev Slots.slotIn (A : Slots G ι S) (P : Chart G ι) (I : Ivl S) (X : MP G ι) : Cut S :=
  (A.obj P).cyl I (A.slot P X)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
