module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Matches.Places
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Map
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-!
# Preserving tapes under amplification or strong maps (statements)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open Arith

class TapeAPI : Prop where
  valid_map {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S}
    {m : Map R S} {L} {t : Tape P L} :
    m.Matches P Q t.uses → t.Valid → (t.map m Q).Valid

  full_map {R S : Arith} [Coherent R] [Coherent S]
    {P : PrimePlaces R} {Q : PrimePlaces S}
    {m : Map R S} {L} {t : Tape P L} :
    m.Matches P Q t.uses → t.Full → (t.map m Q).Full

  valid_amplify {R : Arith} [NeutralTensor R] {P : PrimePlaces R}
    {A : R.Bundle} {L} {t : Tape P L} :
    A.Neutral → 0 < A.rank → t.Valid → (t.amplify A).Valid

  full_amplify {R : Arith} [Coherent R] {P : PrimePlaces R}
    {A : R.Bundle} {L} {t : Tape P L} :
    A.Neutral → 0 < A.rank → t.Full → (t.amplify A).Full

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap
