module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ArrowTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorAlgebra

/-!
# Divisor theory interface
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}

/-- Main lattice and naturality laws. -/
class DivisorLaws (A : Slots G ι S) : Prop where
  divisorAlgebra (h : A.Scene) : A.DivisorAlgebra
  divisor_le_iff {D E : A.Divisor} (h : A.Scene) {P : Chart G ι} (hp : E.deg < P.width) :
    D ≤ E ↔ D P ≤ E P
  sup_apply (D E : A.Divisor) (h : A.Scene) (P) :
    (D ⊔ E : A.Divisor) P = D P ⊔ E P
  natural (D : A.Divisor) (h : A.Scene) {P Q a} (ha : A.Horizontal P Q a) :
    a.image (D P) ≤ D Q
  descend {D E : A.Divisor} (h : A.Scene) (hle : D ≤ E) {P Q : Chart G ι}
      (hq : D.deg < Q.width) (hp : Q.width - D.deg ≤ P.width - E.deg) :
    ∃ a, A.Good P Q a ∧ a.image (E P) = D Q

namespace Scene
export DivisorLaws (divisorAlgebra divisor_le_iff descend)
end Scene

namespace Divisor
export DivisorLaws (sup_apply natural)
end Divisor

end Slots

class DivisorTheory : Prop extends ArrowTheory where
  divisors {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
    [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
    [T2Space G] [SecondCountableTopology G] [Uncountable ι]
    {S : Space} (A : Slots G ι S) : A.DivisorLaws

attribute [instance low] DivisorTheory.divisors

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
