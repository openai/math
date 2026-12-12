module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.API
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Allowances for realizing a job

The anchor log-width is at most `B`. The low letters cost extra: we mark
them with a special log-width charge `η`. After running the expression
we want to be able to read off the saving from `m` pads (which incurred
no such charge), while controlling the overheads from splits, coefficients
and branching.

Running a formula needs a log-width allowance above that of its input.
`charge` computes the allowance from the mass and worst-case degrees.
All nodes count for degrees, not just those contributing to nonzero
coefficients, since even splitting a zero signal can produce nonzero pieces.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization

open Real

variable (p : Params)

/-- Parameter for the fan-splitting estimate. Its inverse is the tolerance per split. -/
def Q : ℝ := exp ((p.B : ℝ) ^ 50)

/-- Log-width overhead allowed per split. -/
def overhead : ℝ := 10000 * (log (Q p)) ^ 2

theorem base_le_Q : (p.B : ℝ) ≤ Q p := by scl unfold [Q] only [p.lower]

theorem cells_le_Q : exp ((p.B : ℝ) ^ 4) ≤ Q p := by scl unfold [Q] only [p.lower]

theorem walls_le_Q : p.Z ≤ Q p := by scl unfold [Q, Params.Z] only [p.bounds]

theorem overhead_nonneg : 0 ≤ overhead p := by unfold overhead; positivity

/-- One anchor split and one split for each letter occurrence (number of leaves). -/
theorem birth {n : ℕ} (hn : n ≤ exp ((p.B : ℝ) ^ 30)) :
    1 / Q p + n * (1 / Q p) ≤ p.tol := by
  scl unfold [Q, Params.tol] only [p.lower, hn]

variable (η : ℝ) {C : Type}

/-- Charge for splits and letters. The ordinary degree counts the most splits
along any path; the `cost` degree counts the most low letters along any path. -/
def splitCharge (f : Expr C (Letter p.B)) : ℝ :=
  f.deg (fun _ => 1) * ((p.B : ℝ) ^ 3 + overhead p) + f.deg Letter.cost * η

/-- Total charge, including coefficient / branching overhead. -/
def charge (f : Expr C (Letter p.B)) : ℝ :=
  log f.mass + splitCharge p η f

variable {η}

theorem charge_nonneg (hη : 0 ≤ η) (f : Expr C (Letter p.B)) : 0 ≤ charge p η f := by
  have hm : 0 ≤ log f.mass := log_nonneg (by exact_mod_cast f.mass_pos)
  have := overhead_nonneg p
  unfold charge splitCharge
  positivity

theorem exp_charge (f : Expr C (Letter p.B)) :
    exp (charge p η f) = f.mass * exp (splitCharge p η f) := by
  rw [charge, exp_add, exp_log (Nat.cast_pos.mpr f.mass_pos)]

variable (η)

theorem charge_diag (z : ℤ) (keep : C → Bool) (i : C) :
    |((if keep i then z else 0 : ℤ) : ℝ)| ≤ exp (charge p η (.diag z keep)) := by
  rw [exp_charge]
  split <;> simp [Expr.mass, splitCharge, Expr.deg]

theorem charge_block (i j : C) (l : Letter p.B) :
    charge p η (.block i j l) = ((p.B : ℝ) ^ 3 + l.cost * η) + overhead p := by
  simp [charge, splitCharge, Expr.mass, Expr.deg]
  ring

theorem charge_mul (f g : Expr C (Letter p.B)) :
    charge p η (.mul f g) = charge p η f + charge p η g := by
  have hm (e : Expr C (Letter p.B)) : (e.mass : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr e.mass_pos.ne'
  simp only [charge, splitCharge, Expr.mass, Expr.deg, Nat.cast_mul, Nat.cast_add]
  rw [log_mul (hm _) (hm _)]
  ring

variable {η}

/-- With input log-width `h`, absolute widths of both branches add up to
no more than the charged absolute width for their sum. -/
theorem charge_add (hη : 0 ≤ η) (h : ℝ) (f g : Expr C (Letter p.B)) :
    exp (h + charge p η f) + exp (h + charge p η g) ≤
      exp (h + charge p η (.add f g)) := by
  have := overhead_nonneg p
  rw [exp_add, exp_add, exp_add, ← mul_add, exp_charge, exp_charge, exp_charge,
    Expr.mass, Nat.cast_add, add_mul]
  simp only [splitCharge, Expr.deg]
  gcongr <;> simp

/-- Width available exceeds anchor + initial split overhead + total run charge +
final loss (log number of cells). -/
theorem width_with_charge [Fintype C] [DecidableEq C] {t : C → ℝ}
    (hη : 0 ≤ η) {f : Expr C (Letter p.B)} (hf : IsCorrection p t f) :
    p.B + overhead p + charge p η f + (p.B : ℝ) ^ 4 ≤
      ((p.d : ℝ) - p.m) * η + p.m * (p.B : ℝ) ^ 200 := by
  have hmd : p.m ≤ p.d := by scl unfold [Params.d] only [p.lower]
  have hc : (f.deg Letter.cost : ℝ) ≤ (p.d : ℝ) - p.m := by exact_mod_cast hf.cost
  unfold charge splitCharge overhead Q
  rw [log_exp]
  scl unfold [Params.k] only [p.lower, hη, f.mass_pos, hf.mass, hf.deg, hc]

/-- Therefore split-input widths are in range of the fan estimate. -/
theorem width_le_Q (hη : 0 ≤ η) (hη' : η ≤ (p.B : ℝ) ^ 402) :
    ((p.d : ℝ) - p.m) * η + p.m * (p.B : ℝ) ^ 200 ≤ Q p := by
  scl unfold [Q, Params.d] only [p.bounds, hη, hη']

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization
