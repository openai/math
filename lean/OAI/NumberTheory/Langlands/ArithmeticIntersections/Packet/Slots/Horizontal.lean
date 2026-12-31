module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotView

/-!
# Horizontal arrows

See P1 stabilization:arrows. We work on all of an ambient saturated space
of slots; the definitions do not use a distinguished regular subsystem.
All arrows are represented by their graphs, with denominators retained.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : PP Mat} (A : Slots G ι S) (P Q : Chart G ι)

/-- A horizontal arrow represented by its graph. -/
structure Horizontal (a : Cut S) : Prop where
  hom : a.Hom (A.obj P) (A.obj Q)
  slot_le (X : MP G ι) : a.image (A.slot P X) ≤ A.slot Q X

/-- Slot surjectivity at the given epoch. -/
def OntoAt (a : Cut S) (i : ι) : Prop :=
  ∀ f : Profile G,
    a.image (A.slot P (Finsupp.single i f)) = A.slot Q (Finsupp.single i f)

/-- Good arrow. -/
structure Good (a : Cut S) : Prop where
  horizontal : A.Horizontal P Q a
  infinite : {i : ι | A.OntoAt P Q a i}.Infinite

/-- Horizontal isomorphism. -/
structure HIso (a : Cut S) : Prop where
  horizontal : A.Horizontal P Q a
  rev_horizontal : A.Horizontal Q P a.rev

/-- Restriction by X of a horizontal arrow into Q. Both packet arguments
become cut by X; post-composing with the projection is already saturated. -/
def res (X : MP G ι) (a : Cut S) : Cut S := a ≫ₖ A.proj Q X

/-- Two arrows are isomorphic via packet isomorphisms. -/
def ArrowIso (a : Cut S) (P' Q' : Chart G ι) (b : Cut S) : Prop :=
  ∃ u v, A.HIso P P' u ∧ A.HIso Q Q' v ∧ a ≫ₖ v = u ≫ₖ b

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
