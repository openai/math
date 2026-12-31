module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Descent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Matches.Places
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient

/-!
# Phase descent under EC (statement)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open Arith

class DescentAPI : Prop where
  descends {R S : Arith} [Ambient R] [Ambient S] [Full S] {Λ}
    {P : PrimePlaces R} {Q : PrimePlaces S} {m : Map R S} :
    R.EC Λ → S.Trimmed → m.Matches P Q Set.univ →
    Descends m P Q

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap
