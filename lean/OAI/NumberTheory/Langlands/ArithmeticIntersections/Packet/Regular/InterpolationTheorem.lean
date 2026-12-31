module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Compare
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Splitting
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripRight

/-!
# Splitting Theorem

See `Palette`, `Grove`, `Compare`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

open _root_.Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {S : Space} {ι : Type} {A : Slots G ι S}

variable [T2Space G] [SecondCountableTopology G] (h : A.Seams)

private lemma rind : Rind G := fun c _ ha => c.exists_trim ha

/-- Splitting and simultaneous rank choice, including extra
generators. Assume compatibility in the form `Readable`. -/
theorem splitting_regular
    {T : Grove A} (c : T.Clean) (r : T.Each Readable) :
    Splitting (T.palette h) ∧ Simultaneous (T.palette h) :=
  splitting_of_rind h rind c r

/-- Splitting and simultaneous rank choice when using only
slot generators, e.g. fresh slots. -/
theorem splitting_slots
    {T : Grove A} (c : T.Clean) (no_extra : T.Each (fun p => ∀ x, ¬ p.extra x)) :
    Splitting (T.palette h) ∧ Simultaneous (T.palette h) :=
  splitting_no_extra_of_rind h rind c no_extra

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
