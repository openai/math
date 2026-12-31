module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Post

/-!
# Horizontal arrows between packet pairs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : PP Mat} (A : Slots G ι S)
variable (P Q : Post G ι)

/-- Horizontal arrow on a pair. Slot orientation. -/
structure Arrow (a : Cut S) : Prop where
  hom : a.Hom (P.box A) (Q.box A)
  slot (i X) : a.image (P.slot A i X) ≤ Q.slot A i X

/-- Horizontal epic. -/
structure Epic (a : Cut S) : Prop extends Arrow A P Q a where
  ran : a.ran = (Q.box A).hi

/-- Horizontal isomorphism. -/
structure Twin (a : Cut S) : Prop extends Arrow A P Q a where
  rev_arrow : Arrow A Q P a.rev

/-- Descend along an axis-pair slot. -/
def restrict (a : Cut S) (X : Bool → MP G ι) : Cut S :=
  a ≫ₖ ((Q.cut X).box A).ident

end OAI.NumberTheory.Langlands.BlochKato.Square
