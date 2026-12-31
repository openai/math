module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Emit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Laws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Place

/-!
# Transporting emitter tapes

API theorem statements. See `Emit` for data.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
open Arith

/-- Transport of emitter tape laws. -/
class TransportAPI : Prop where
  map {R S : Arith} [Coherent R] [Coherent S] {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
    {m : Arith.Map R S} {Q : PrimePlaces S} :
    t.Laws → m.Strong → (∀ p, m.place (P.place p) = Q.place p) → (t.map m Q).Laws
  amplify {R : Arith} [Coherent R] [NeutralTensor R] {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
    {A : R.Bundle} :
    t.Laws → A.Neutral → 0 < A.rank → (t.amplify A).Laws
  bip {R : Arith} [Coherent R] {P : PrimePlaces R} {L : ℝ} {t s : ETape P L} :
    t.Laws → s.Laws → (t.bip s).Laws

namespace Laws

export TransportAPI (map amplify bip)

end Laws

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
