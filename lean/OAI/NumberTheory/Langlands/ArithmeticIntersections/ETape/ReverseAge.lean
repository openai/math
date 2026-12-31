module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.EmitterBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full

/-!
## Emitter-side slot range estimate
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith

class AgeAPI : Prop where
  /-- The radial range contains ages through
  `B.age − s − 2δ`, for motion by `s` on a window costing `δ`. -/
  age {R : Arith} [Full R] {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
    (ht : t.Valid) (p : Nat.Primes) (B : Box L)
    {u w : ℝ} (le : u ≤ w) {s} (step : w-u = s * logPrime p)
    {a b : ℝ} (win : a ≤ b) {δ} (dep : b-a ≤ δ * logPrime p * B.band.lower)
    {C} (sub : C ≤ B) (band : C.band = B.band) (ag : C.age ≤ B.age-s-2*δ) :
    (t.resR p B C u a b).range ≤ (t.radSR p p B u w a b).range

namespace Valid

export AgeAPI (age)

end Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
