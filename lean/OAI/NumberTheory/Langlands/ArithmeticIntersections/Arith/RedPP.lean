module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.OfCategory

/-!
# The predicate system of a window
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {v : Place R}

namespace Place

variable (v) (a b : ℝ)

/-- Bundle reduction on a window. -/
@[instance_reducible] def red : AF R.B R.C :=
  R.obj.seq (v.reduce a b)

/-- Window predicate system. -/
@[instance_reducible] def redPP : PP R.B :=
  (v.red a b).pp

/-- Window-slide arrow as a natural transformation. -/
def slideAT (c d : ℝ) : AT (v.red a b) (v.red c d) where
  app X := v.slide a b c d (R.obj X)
  natural f := (wr_seq_wl (R.obj.map f) _).trans (wl_seq_wr ..).symm

end Place

/-- Specialization, in predicate-system notation. -/
def Specialization.ppSp (s : Specialization v) (a b : ℝ) {X : R.B}
    (p : R.gen.pp.pred X) : (v.redPP a b).pred X :=
  s.sp a b X p

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
