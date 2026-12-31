module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion
public import OAI.NumberTheory.Langlands.Cosparse
public import OAI.NumberTheory.Langlands.CompactBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase

/-!
# Lie levels

`IsLevel` is formulated in terms of a `PrimeMotion`. We allow sparse omissions
(as in Paper 6). Nominal bandwidth 1/50. Application as in the papers presupposes
the ambient arithmetic axioms.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

public noncomputable section

/-- A witness as in Paper 2 `fc:lev:level` exists. -/
def HasWitness {R : Arith} {P : PrimePlaces R} {G : Type}
    [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    (m : PrimeMotion P G) : Prop :=
  ∃ (t : Tape P (1/50)) (l : t.Label G), t.Full ∧ l.Phase m

/-- Level conditions on a prime motion with values in a compact Lie group. -/
structure IsLevel {R : Arith} {P : PrimePlaces R} {G : Type}
    [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    (m : PrimeMotion P G) : Prop where
  retained_mem : m.retained ∈ cosparse
  continuous_h (p : Nat.Primes) : p ∈ m.retained → Continuous (m.h p)
  measurable_h (p : Nat.Primes) : Measurable (m.h p)
  horizon : m.Horizon
  hasWitness : m.HasWitness

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion
