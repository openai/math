module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Evaluation profiles of coherent objects

Paper 2 `fc:O7:local`, `fc:O7:displacement`. Also extends the
evaluation profile on local torsion objects (Paper 1).

Use physical durations in place units; multiply by place weight to
compare with degree. `e.trace X t` is evaluated length seen through
the window [-t,0]; zero for nonpositive durations. `e.slope X t`
is right derivative of trace (constant extension at left).
`e.loss X` is limiting trace, possibly infinite.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open Set
open scoped Ac ENNReal

variable {R : Arith} {v : Place R} (e : v.Eval)

/-- Evaluated length on a window of duration `t`. -/
def trace (X : R.C) (t : ℝ) : ℝ :=
  e.len (v.reduce (-t) 0 X)

/-- Right derivative of trace (at max t 0). -/
def slope (X : R.C) (t : ℝ) : ℝ :=
  derivWithin (e.trace X) (Ioi (max t 0)) (max t 0)

/-- Total evaluated length. -/
def loss (X : R.C) : ℝ≥0∞ :=
  ⨆ t : ℝ, ENNReal.ofReal (e.trace X t)

/-- Stabilization: evaluated total obeys a finite-window bound. -/
def Done (X : R.C) (t : ℝ) : Prop :=
  e.loss X ≤ ENNReal.ofReal (e.trace X t)

theorem trace_nonneg (X) (t) : 0 ≤ e.trace X t := e.len_nonneg _
theorem continuous_trace (v : Place R) (X) (t) :
    Continuous (fun e : v.Eval => e.trace X t) := continuous_len v _

theorem trace_le_loss (X) (t) : ENNReal.ofReal (e.trace X t) ≤ e.loss X :=
  le_iSup (fun r => ENNReal.ofReal (e.trace X r)) t

theorem Done.loss {e : v.Eval} {X t} (h : e.Done X t) :
    e.loss X = ENNReal.ofReal (e.trace X t) :=
  h.antisymm (e.trace_le_loss ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
