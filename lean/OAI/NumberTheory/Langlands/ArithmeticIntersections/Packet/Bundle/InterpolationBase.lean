module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Bundle.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotView
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMobile

/-!
# Physical packet input (MS corner bridge)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Cut
namespace Bundle

open Langlands

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} {S : Space}

/-- Principal packet in frame coordinates. -/
def full (S : Space) (p : Pack) : Ivl S :=
  (axis p.keys).ivl

/-- We are given slots and helper splittings, all in a *single* ambient array.
For the MS use corners and coordinates from fresh-slot frames (also use residual
charts on width-two wires to supply our extra principal packets of width one).
For splittings, fresh summands of rank 1/d in the helper wire. -/
structure Physical (x : Pack → MP G ι → Cut S) : Prop where
  has (p f) : (full S p).Has (x p f)
  join (p f f') : x p (f ⊔ f') = x p f ⊔ x p f'
  rank (p f) : (x p f).rk = min p.size f.mass
  mobile (g : Sym) (p f) : g • x p f = x (g • p) f
  /-- In the unit: d summands with a common complement. -/
  pieces (p : Pack) : ∃ (C : Cut S) (X : Fin p.width → Cut S),
    Supports {helper p} C ∧ C.rk = 1 - 1 / p.size ∧ Finset.univ.sup X = Cut.unit ∧
    ∀ i, Supports {helper p} (X i) ∧ Disjoint C (X i) ∧ C ⊔ X i = Cut.unit

/-- A coordinatization in which slots have identical blocks. -/
def Logo (x : Pack → MP G ι → Cut S) (p : Pack) (y : MP G ι → S.pred Mat.one) : Prop :=
  ∃ a, Supports (duo p) a ∧ Iso a (full S p) (full S p) ∧
    ∀ f, a.image (x p f) = copies p.keys (y f)

end Bundle
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
