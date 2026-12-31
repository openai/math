module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

/-!
# Extreme and specialization length API (statements)
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-- Selected evaluations are extreme. -/
class EvalExtreme : Prop where
  isExtreme {R : Arith} {v : R.Place} (e : v.Eval) : v.IsExtremeState e.len

/-- Evaluated length on all specialized cuts is proportional to rank. -/
class EvalRank : Prop where
  len_sp' {R : Arith} {v : R.Place} (e : v.Eval) (s : Specialization v) [s.Good]
    (a b : ℝ) (A : R.Bundle) (X : A.Cut) :
    e.len (s.sp a b A X).obj = width a b * R.rank X.obj

theorem Place.Eval.len_sp [EvalRank] {R : Arith} {v : R.Place} (e : v.Eval)
    (s : Specialization v) [s.Good] (a b : ℝ) (A : R.Bundle) (X : A.Cut) :
    e.len (s.sp a b A X).obj = width a b * R.rank X.obj :=
  EvalRank.len_sp' ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
