module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cylinder
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Triangle

/-!
# Horizontal arrows between pairs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : PP Mat} (A : Slots G ι S) (P Q P' Q' : Chart G ι)

/-- Horizontal morphism of packet pairs. The two charts in each pair
should be on distinct wires. -/
structure BiHorizontal (a : Cut S) : Prop where
  hom : a.Hom (A.box P Q) (A.box P' Q')
  left (X : MP G ι) :
    a.image (A.slotIn P (A.obj Q) X) ≤ A.slotIn P' (A.obj Q') X
  right (X : MP G ι) :
    a.image (A.slotIn Q (A.obj P) X) ≤ A.slotIn Q' (A.obj P') X

/-- Horizontal isomorphism of pairs. -/
structure BiHIso (a : Cut S) : Prop where
  horizontal : A.BiHorizontal P Q P' Q' a
  rev_horizontal : A.BiHorizontal P' Q' P Q a.rev

/-- Slot of paired cuts; in use this is the sum of the two slots. -/
def biSlot (X Y : MP G ι) : Cut S := (A.box (P.cut X) (Q.cut Y)).lo

/-- Projection of a box by cuts. -/
def biProj (X Y : MP G ι) : Cut S := (A.box (P.cut X) (Q.cut Y)).ident

/-- Restriction of a horizontal arrow with target `(P',Q')`. -/
def biRes (X Y : MP G ι) (a : Cut S) : Cut S := a ≫ₖ A.biProj P' Q' X Y

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
