module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Draft
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Mirror
public import OAI.NumberTheory.Langlands.Base.Coherent

/-! # Selection theorem interface -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

open Arith

variable {K : LabelKit} {o : Loom K} {B : Base}

/-- The result of selection. The print/recording contract is
two-sided on **any** script.
-/
structure Draft.Valid [HaveSun] [Full B.R] {S : Stage B o} (D : Draft S) : Prop where
  lift : D.lift.Good
  mirror : D.sky.Mirror
  rate (A) : D.sky.gen.rate A = o.rate A
  anchor (t A r) : (D.gen t).line A r = S.anchor t A r
  play {T : Meters.Script K} (M : Sky.Screen B D.sky T) {E} :
    M.Valid E o.rate 1 → (D.record M).Valid E ∧ (D.record M).Level
  coverage {T : Meters.Script K} (P : Tape S T) {E : Set Nat.Primes} :
    E.Nonempty → P.Valid E →
      ∃ M : Sky.Screen B D.sky T, M.Valid E o.rate 1 ∧ (D.record (T := T) M).Agrees P E

/-- Selection theorem. -/
class Theory : Prop where
  select {K : LabelKit} {o : Loom K} {B : Base} [HaveSun] [B.Valid]
    (S : Stage B o) : S.Valid → ∃ D : Draft S, D.Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

