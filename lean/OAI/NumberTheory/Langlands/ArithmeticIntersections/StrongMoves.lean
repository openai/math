module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.QAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.GenericLMS

/-!
# Specialization and row cost across strong extensions

Auxiliary API used in the Q realization proof.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith

class StrongMoves : Prop where
  spec [LMS.CompletionTheory.{0}] [HaveCanSpec]
    {R S : Arith} [Full R] [Trimmed R] [Full S] [Trimmed S]
    {m : Map R S} (hs : m.Strong) {v : R.Place} {w : S.Place} (h : m.place v = w)
    {A : Row R.B} (x : R.generic A) :
    w.canSun (m.generic x) = m.loc h (v.canSun x)
  cost [LMS.CompletionTheory.{0}] [HaveCanSpec]
    {R S : Arith} [Full R] [Trimmed R] [Full S] [Trimmed S]
    {m : Map R S} (hs : m.Strong)
    {A : Row R.B} (hn : A.bdl.Neutral) (x : R.generic A) :
    S.rowCost (m.generic x) = R.rowCost x

end OAI.NumberTheory.Langlands.ArithmeticIntersections
