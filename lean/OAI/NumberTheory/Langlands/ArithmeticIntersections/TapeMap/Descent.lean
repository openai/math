module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Motion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase

/-!
# Phase descent (statement)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open Arith

variable {R S : Arith}

/-- Descend a phase along an extension while matching countably many
evaluation coordinates. Used to compare a possible new level in the
extension against all the levels of a countable skeleton in the base. -/
def Descends (m : Map R S) (P : PrimePlaces R) (Q : PrimePlaces S) : Prop :=
  ∀ {L} {t : Tape Q L}
    {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [T2Space G]
    {l : t.Label G} {d : PrimeMotion Q G},
    t.Full → l.Phase d →
    ∀ (xs : Set R.C), xs.Countable →
    ∃ (t' : Tape P L) (l' : t'.Label G) (d' : PrimeMotion P G),
      t'.Full ∧ l'.Phase d' ∧ d'.retained = d.retained ∧
      ∀ p ∈ d.retained, ∀ e, ∃ e',
        d'.h p e' = d.h p e ∧
        ∀ X ∈ xs, e'.len X = (m.eval (P.place p) (Q.place p) e).len X

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap
