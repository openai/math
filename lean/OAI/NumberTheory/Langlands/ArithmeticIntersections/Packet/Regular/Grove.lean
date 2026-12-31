module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.PaletteProduct
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS

/-!
# Regular systems

A leaf supplies a packet of positive width, infinitely many epochs
(we take slots on these epochs as generators), and any desired
additional unary generators `extra`.
E.g., choose full-packet leaves with

* all the fresh epochs and no extras (fresh system); or
* all epochs and some comparison-compatible extras (regular system).

We work in the full tensor product on a finite nonempty list of wires.
This list, including the leaf data, is given as a binary tree `Grove`.

Here are the systems; comparison compatibility is defined in `Compare`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

open _root_.Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {S : Space} {ι α : Type} {A : Slots G ι S}

structure Leaf (A : Slots G ι S) where
  P : Chart G ι
  pos : 0 < P.width
  epochs : Set ι
  many : epochs.Infinite
  extra : Cut S → Prop
  unary {x} : extra x → (A.obj P).Has x ∧ Supports {P.wire} x

def Leaf.palette (p : Leaf A) (h : A.Seams) : Palette S where
  base := A.obj p.P
  seed x := (∃ X : MP G ι, (X.support : Set ι) ⊆ p.epochs ∧ x = A.slot p.P X) ∨
             p.extra x
  has := by
    rintro x (⟨_,_,rfl⟩|e)
    · exact h.mds.has_slot ..
    · exact (p.unary e).1

inductive Grove (A : Slots G ι S)
 | leaf (p : Leaf A)
 | pair (l r : Grove A)


namespace Grove

def wires : Grove A → Set Wire
 | .leaf p => {p.P.wire}
 | .pair l r => l.wires ∪ r.wires

/-- All leaf wires distinct. -/
def Clean : Grove A → Prop
 | .leaf _ => True
 | .pair l r => l.Clean ∧ r.Clean ∧ Disjoint l.wires r.wires

/-- A condition throughout the leaves of a grove. -/
def Each (u : Leaf A → Prop) : Grove A → Prop
 | .leaf p => u p
 | .pair l r => l.Each u ∧ r.Each u

/-- Base product and choice of generators (cylinders). Use with `Gen`. -/
def palette (h : A.Seams) : Grove A → Palette S
 | .leaf p => p.palette h
 | .pair l r => (l.palette h).product (r.palette h)

end Grove
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
