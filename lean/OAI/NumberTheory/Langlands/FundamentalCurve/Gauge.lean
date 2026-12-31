module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalProfile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BraidTotal

/-!
# Gauges for calibration by horizontal isogenies

Repackage calibrators of P2 fc:O12:calibration. Work in a category `R` (for us,
uncompleted horizontal) with one or more realizations `R → S` into categories
with places. A good supply of calibrators in each place shows certain
vertical measurements (over `S`) are recoverable from the horizontal point.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

/-- A gauge is the data to calibrate at a given depth (depth not part of
the data). -/
structure Gauge (R : Arith) where
  B : R.Bundle
  U : Sb B.obj
  pos : 0 < B.rank
  torsion : IsTorsion U.quot

namespace Gauge

attribute [instance] torsion

variable {R S : Arith} (g : Gauge R)

/-- Displacement of `g` as seen through `i` is between s and t. To be used
for rank-preserving `i`. -/
structure Between (i : TMap R S) {v : S.Place} (e : v.Eval) (s t : ℝ) : Prop where
  lower : e.trace (i.c g.U.quot) s = g.B.rank * max s 0
  upper : e.Done (i.c g.U.quot) t

/-- Gauge realized along `i` spends all its degree at v. -/
def Spends (i : TMap R S) (v : S.Place) : Prop :=
  v.total (i.c g.U.quot) = S.deg (i.c g.U.quot)

/-- Tight calibration throughout a place. -/
structure Tight (i : TMap R S) (v : S.Place) (s t : ℝ) : Prop where
  spends : g.Spends i v
  between (e : v.Eval) : g.Between i e s t

end Gauge

/-- Situation comparing two realizations into the same ambient arithmetic
(at a fixed place), scaling degree and tightly calibrating together.
Will typically be used for a horizontal realization `i` and `j` its
composition with a translation. -/
structure CommonCalibration {R S : Arith} (i j : TMap R S) (v : S.Place)
    (c : ℝ) : Prop where
  pos : 0 < c
  rank (A) : S.rank (i.g A) = R.rank A
  rank' (A) : S.rank (j.g A) = R.rank A
  deg (X) : S.deg (j.c X) = c * S.deg (i.c X)
  tight : ∀ ⦃s t : ℝ⦄, 0 < s → s < t → ∃ g : Gauge R,
    g.Tight i v s t ∧ g.Tight j v (c * s) (c * t)

end OAI.NumberTheory.Langlands.FundamentalCurve
