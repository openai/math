module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.CoreAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid
public import OAI.NumberTheory.Langlands.LevelScalar
public import OAI.NumberTheory.Langlands.BaseDual

/-!
# Scalar core laws needed
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {B E : Base} {r : Reversal B.R E.R}

/-- Scalar sample. -/
abbrev sm (B : Base) := B.P.scalarMotion.sample

structure Tone (B : Base) : Prop where
  places : B.P.Valid
  action : (sm B).Action

/-- Scalar core families correspond under reversal. -/
structure Bridge (r : Reversal B.R E.R) : Prop where
  left : Tone B
  right : Tone E
  dual : B.Dual E r
  iff (A : B.R.Bundle) (X : TimeGroup Unit → A.Cut) :
    (sm E).IsCoreFamily (r.bundle A) (fun z => r.cut (X z)) ↔
    (sm B).IsCoreFamily A X

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork
