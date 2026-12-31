module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pack
public import OAI.NumberTheory.Langlands.MP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mat
public import OAI.NumberTheory.Langlands.PPLength
public import OAI.NumberTheory.Langlands.PPTerm.Term

/-!
# Input slots: interpolation and indiscernibility

The slots in these predicates are in normalized coordinates: a full packet
of integer width n is represented in one copy of the common unit. Multiply
rank by n to get packet rank.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Langlands

open Set Filter Langlands.TimeGroup
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι κ : Type}

/-- Exact interpolation. -/
structure UnitMDS (S : RankPP Mat) (slot : Pack → MP G ι → S.pred Mat.one) : Prop where
  sup (p : Pack) (f g : MP G ι) : slot p (f ⊔ g) = slot p f ⊔ slot p g
  len (p : Pack) (f : MP G ι) : p.size * S.len (slot p f) = min p.size f.mass

variable (G κ) in
/-- Variables for slot expressions. -/
inductive SlotVar : Mat → Type
  | slot (p : Pack) (f : MP G κ) : SlotVar Mat.one

/-- Slot evaluation after reindexing epochs. -/
def slotEval (S : RawPP Mat) (slot : Pack → MP G ι → S.pred Mat.one)
    (e : κ → ι) : ∀ {a}, SlotVar G κ a → S.pred a
  | _, .slot p f => slot p (f.mapDomain e)

/-- Generic ranks of finite PP calculations do not distinguish epochs
except for their relative order. No condition on gauges. -/
def UnitIndisc [LinearOrder ι] (S : RankPP Mat) (slot : Pack → MP G ι → S.pred Mat.one) :
    Prop :=
  ∀ {κ : Type} [LinearOrder κ] [Finite κ]
    (e e' : κ → ι), StrictMono e → StrictMono e' →
    ∀ {a} (t : PPTerm (SlotVar G κ) a),
    S.len (t.eval (slotEval S.toRawPP slot e)) =
    S.len (t.eval (slotEval S.toRawPP slot e'))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
