module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Stream
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.FP


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact

open Filter FP

/-! ## Expression language -/

/-- A real algebraic number. -/
abbrev Scalar := ℚ × ℚ × List (ℕ × ℚ)

namespace Scalar

variable (s : Scalar)

def scale : ℚ := max 1 (2 * (s.2.2.map fun (i,a) => (i+1 : ℚ) * |a|).sum)

def step (x : ℝ) : ℝ := (s.2.2.map fun (i,a) => a * x^i).sum / (scale s : ℝ)

/-- Use the unique fixed point in [-1,1]. -/
def value : ℝ := s.1 + s.2.1 * Classical.epsilon fun x => |x| ≤ 1 ∧ step s x = x

def bound : ℚ := |s.1| + |s.2.1|

end Scalar

/-- Bivariate polynomial. -/
abbrev Poly := List (ℕ × ℕ × Scalar)

namespace Poly

variable (P : Poly)

def weight : ℚ := (P.map fun (i,j,s) => 32^i * (j+1 : ℚ) * Scalar.bound s).sum

def eval (t y : ℂ) : ℂ := (P.map fun (i,j,s) => t^i * y^j * Scalar.value s).sum

def small (t y : ℂ) : ℂ := P.eval t y / ((max 1 (2 * P.weight) : ℚ) : ℂ)

end Poly

/-- Algebraic branch, with univariate dependent variable. -/
abbrev Branch := Poly × Poly × Poly

namespace Branch

variable (b : Branch)

def step : ℂ → ℂ → ℂ := Poly.small b.1
def denom (t y : ℂ) : ℂ := 1 + Poly.small b.2.1 t y
def h (t y : ℂ) : ℂ := Poly.eval b.2.2 t y / b.denom t y

/-- At the unique fixed point (specifying the sheet). -/
def fn (t : ℂ) : ℂ :=
  b.h t (Classical.epsilon fun y => ‖y‖ ≤ 1 ∧ b.step t y = y)

def integral : ℝ := ∫ t : ℝ in 0..1, (b.fn t).re

def bound : ℚ := 2 * Poly.weight b.2.2

structure Sound : Prop where
  root (t) : ‖t‖ ≤ 2 → ∃! y, ‖y‖ ≤ 1 ∧ b.step t y = y
  interior (t y) : ‖t‖ ≤ 2 → ‖y‖ ≤ 1 → ‖b.step t y‖ < 1
  contraction (t y z) : ‖t‖ ≤ 2 → ‖y‖ ≤ 1 → ‖z‖ ≤ 1 →
    ‖b.step t y - b.step t z‖ ≤ ‖y-z‖ / 2
  safe (t y) : ‖t‖ ≤ 2 → ‖y‖ ≤ 1 → b.denom t y ≠ 0 ∧ ‖b.h t y‖ ≤ b.bound
  analytic (t) : ‖t‖ ≤ 2 → AnalyticAt ℂ b.fn t
  real (t : ℝ) : |t| ≤ 2 → (b.fn t).im = 0

end Branch

/-- A period expression. -/
abbrev Expression := ℚ × List (List Branch)

namespace Expression

variable (e : Expression)

/-- Rational multiple, forced positive. -/
def factor : ℚ := if 0 < e.1 then e.1 else 1

/-- Leading square of side number-of-rows; entries default zero-branch. -/
def matrix : Matrix (Fin e.2.length) (Fin e.2.length) ℝ :=
  .of fun i j => Branch.integral ((e.2[i])[j.val]?.getD ([],[],[]))

def value : ℝ := e.factor * |e.matrix.det|

end Expression

/-! ## Binary-splitting certificates -/

def theta (f : ℂ → ℂ) (t : ℂ) : ℂ := t * deriv f t

namespace Branch

variable (b : Branch)

/-- Operator in t and the Euler operator annihilating this branch. -/
def Test {m : ℕ} (q : Fin m → Fin m → ℚ) : Prop :=
  ∀ᶠ t in nhds 0, ∑ i, t^i.val * ∑ j, q i j * (theta^[j.val] b.fn t) = 0

def taylor (n : ℕ) : ℝ := (iteratedDeriv n b.fn 0).re / n.factorial

structure Fast : Prop where
  operator : ∃ m, ∃ q : Fin m → Fin m → ℚ, q ≠ 0 ∧ b.Test q
  recurrence {m} (q : Fin m → Fin m → ℚ) : b.Test q → ∀ n : ℕ, m ≤ n →
    ∑ i, (∑ j, (q i j : ℝ) * ((n-i.val : ℕ) : ℝ)^j.val) * b.taylor (n-i.val) = 0
  precision (n : ℕ) :
    |b.integral - ∑ k ∈ Finset.range (n+1), b.taylor k / (k+1)| ≤ (b.bound : ℝ) / 2^n

end Branch

/-! ## Algorithm and theorem -/

structure RecoveryTheorem : Prop where
  scalar (s : Scalar) :
    (∃! x, |x| ≤ 1 ∧ s.step x = x) ∧ IsAlgebraic ℚ s.value
  branches (b : Branch) : b.Sound ∧ b.Fast
  /-- Uniform polytime numerical evaluation to absolute precision. -/
  numerical : ∃ g : Expression × ℕ → ℚ, F g ∧ ∀ e n, |e.value - g (e,n)| ≤ 1 / 2^n
  /-- Uniform polytime selection on a prefix of the count stream.
  Eventually exact. -/
  recover : ∃ f : List ℚ → Expression, F f ∧
    ∀ (T : Target) (stream : ℕ → ℚ), Model.Reads T stream →
      ∃ e : Expression, e.2.length = T.g + T.A.rank ∧ e.value = T.X.B ∧
        ∀ᶠ n in atTop, f (Model.prefixList stream n) = e

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact
