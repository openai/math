module

public import OAI.NumberTheory.Transcendence.PolyAction.Defs
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Sigma

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open OAI.NumberTheory.Transcendence.PolyAction MvPolynomial

variable {σ : Type} {E : ℕ}

/-- Exponent indexed by `x`, ranging from 1 through E. -/
def powIdx (x : Fin E) : ℕ := x.val + 1

lemma powIdx_pos (x : Fin E) : 0 < powIdx x := Nat.succ_pos _
lemma powIdx_le (x : Fin E) : powIdx x ≤ E := x.isLt

/-- Factorized expressions for three entries. -/
structure Form (σ : Type) (E : ℕ) where
  /-- Factors, indexed by entry and exponent respectively. -/
  g : Fin 3 → Fin E → MvPolynomial σ ℤ
  /-- Outgoing degree budgets, bounding total degree for each factor. -/
  n : Fin 3 → Fin E → ℕ
  /-- Global degree budget, bounding the sum over factors for each entry. -/
  K : ℕ
  deg : ∀ ℓ x, (g ℓ x).totalDegree ≤ n ℓ x
  bound : ∀ ℓ, ∑ x, powIdx x * n ℓ x ≤ K

/-- Multiplicity budget from Witt vanishing. -/
def quota (ε : ℝ) (T : ℕ) (x : Fin E) : ℕ :=
  ⌊T * (((powIdx x : ℝ) - 1) / 2 - 2 * ε * powIdx x)⌋₊

/-- Reduced multiplicity after reserving copies for separating Taylor coordinates. -/
def quota' (ε : ℝ) (T J : ℕ) (x : Fin E) : ℕ :=
  quota ε T x - 2 * J

namespace Form

variable (F : Form σ E) (ε : ℝ) (T J : ℕ)

/-- Polynomial for entry `ℓ`. -/
def a (ℓ : Fin 3) : MvPolynomial σ ℤ :=
  ∏ x, F.g ℓ x ^ powIdx x

/-- Degree budget per entry. -/
def k (ℓ : Fin 3) : ℕ :=
  ∑ x, powIdx x * F.n ℓ x

lemma k_le (ℓ : Fin 3) : F.k ℓ ≤ F.K := F.bound ℓ

/-- Substitution budget; reduced for the first entry. -/
def mu (ε : ℝ) (ℓ : Fin 3) : ℝ :=
  if ℓ = 0 then F.K - ((F.K : ℝ) - F.k 0) * (1/2 - ε)
  else F.K

/-- Product furnishing divisibility savings for one probe block. -/
def h (ε : ℝ) (T J : ℕ) (ℓ : Fin 3) : MvPolynomial σ ℤ :=
  ∏ x, F.g ℓ x ^ quota' ε T J x

/-- Degree budget for `h`; accounts full budget of each factor even if oversized. -/
def degH (ε : ℝ) (T J : ℕ) (ℓ : Fin 3) : ℕ :=
  ∑ x, quota' ε T J x * F.n ℓ x

/-- Degree budget for multiples of `h` (degree in the complementary factor).
Allows slack for normalization at a target. -/
def L (ε : ℝ) (T J : ℕ) (ℓ : Fin 3) : ℕ :=
  ⌈F.mu ε ℓ * T - F.degH ε T J ℓ⌉₊ + T

lemma T_le_L (ℓ : Fin 3) : T ≤ F.L ε T J ℓ := Nat.le_add_left _ _

/-- Probe row index, with a block for each entry. -/
abbrev Row (ε : ℝ) (T J : ℕ) : Type := Σ ℓ : Fin 3, Mon σ (F.L ε T J ℓ)

/-- Integral probe at a label point, supported in the row block `ℓ`.
Columns are Taylor coefficients through order J. -/
def S (ε : ℝ) (T J : ℕ) (z : σ → ℤ) (ℓ : Fin 3) :
    Matrix (F.Row ε T J) (Mon σ J) ℤ :=
  .of fun r j =>
    if r.1 = ℓ then
      (translate z (F.h ε T J ℓ * monomial r.2.val 1)).coeff j.val
    else 0

lemma S_apply (z : σ → ℤ) (ℓ : Fin 3) (r : F.Row ε T J) (j : Mon σ J) :
    F.S ε T J z ℓ r j =
      if r.1 = ℓ then
        (translate z (F.h ε T J ℓ * monomial r.2.val 1)).coeff j.val
      else 0 := rfl

end Form

end OAI.NumberTheory.ABC.Rational
