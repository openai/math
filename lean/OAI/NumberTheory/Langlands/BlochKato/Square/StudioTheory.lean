module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Studio
public import OAI.NumberTheory.Langlands.BlochKato.Square.Payload
public import OAI.NumberTheory.Langlands.BlochKato.Actuator.Gated
public import OAI.NumberTheory.Langlands.BlochKato.Spines

/-!
# Existence interface for families of square sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

/-- Construct a family of sections from a predicate system with packet slots,
the triangular energy identity, realizations of the two axis divisor systems
along unary slots, and one-good-prime-at-a-time extensions with contact data.
The marker-gate internal actions are compatible.
-/
class StudioTheory : Prop where
  studio {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
    [SecondCountableTopology G] [Uncountable ι] {S : Space} {A : Slots G ι S}
    {B : Surface G} (h : Payload A B.score) (P : Spines B A)
    (k : ∀ p : B.good, Nonempty (P.Opening p))
    (a : Actuator S) (ha : a.Exact) :
    ∃ F : Fam B.D, ∃ _ : Scene F, ∃ _ : Gates F,
      letI := a.gated ha
      Nonempty (Studio A P.axis F)

namespace Payload

export StudioTheory (studio)

end Payload

end OAI.NumberTheory.Langlands.BlochKato.Square
