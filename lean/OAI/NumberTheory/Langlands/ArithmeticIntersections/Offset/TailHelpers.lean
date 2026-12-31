module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid
public import OAI.NumberTheory.Langlands.Mor.SatMono
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpSat

/-!
# Auxiliary results: specialization wrappers
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset

open scoped Ac
open Arith

variable {R : Arith}

theorem range_sp {A B : R.Bundle} {f : Mor A.obj B.obj} (sat : f.SatMono)
    {P : PrimePlaces R} (hp : P.Valid) (p a b) :
    ((P.reduce p a b).map f).range = P.sp p a b B (A.map B f).range := by
  have := hp.spec (p := p) trivial
  exact ((P.spec p).sp_range_sat a b A B sat).symm

theorem sp_bot {P : PrimePlaces R} (hp : P.Valid) (p a b A) :
    P.sp p a b A ⊥ = ⊥ := by
  have := hp.spec (p := p) trivial
  exact (P.spec p).sp_bot a b A

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset
