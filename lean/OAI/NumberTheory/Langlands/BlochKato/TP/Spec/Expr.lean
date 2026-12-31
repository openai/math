module

public import Mathlib.Basic.Real.Basic

/-!
# Word equations and terms used for spectral extension

`Word T` is a syntax for polynomial equations in letters, over ℤ.
`Term T σ` allows in addition cuts and variables from σ.
Both have a simple formalism of clearing denominators.
We use syntax rather than a commutative polynomial ring, for example because this
lets us use calculations in polynomial rings with noncommuting coefficients.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec

/-- Syntax for equations. -/
inductive Word (T : Type*)
  | atom (a : T)
  | int (n : ℤ)
  | add (p q : Word T)
  | mul (p q : Word T)

namespace Word

variable {T R : Type*}

@[simp]
def eval [Ring R] (f : T → R) : Word T → R
  | atom a => f a
  | int n => n
  | add p q => eval f p + eval f q
  | mul p q => eval f p * eval f q

@[simp]
def vars : Word T → List T
  | atom a => [a]
  | int _ => []
  | add p q | mul p q => vars p ++ vars q

/-- Weight when clearing denominators (number of leaves). -/
@[simp]
def weight : Word T → ℕ
  | atom _ | int _ => 1
  | add p q | mul p q => weight p + weight q

theorem weight_pos (p : Word T) : 0 < p.weight := by
  induction p <;> simp only [weight] <;> omega

/-- Evaluate with denominators cleared. If `d` is a central unit,
this should be `d ^ weight p` times the evaluation at `d⁻¹ * f`. -/
@[simp]
def numer [Ring R] (d : R) (f : T → R) : Word T → R
  | atom a => f a
  | int n => d * n
  | add p q => d ^ weight q * numer d f p + d ^ weight p * numer d f q
  | mul p q => numer d f p * numer d f q

end Word

/-- Syntax for test terms. -/
inductive Term (T σ : Type*)
  | atom (a : T)
  | var (x : σ)
  | int (n : ℤ)
  | add (p q : Term T σ)
  | mul (p q : Term T σ)
  | cut (b : ℝ) (p : Term T σ)

namespace Term

variable {T σ R : Type*}

@[simp]
def eval [Ring R] (c : ℝ → R → R) (f : T → R) (g : σ → R) : Term T σ → R
  | atom a => f a
  | var x => g x
  | int n => n
  | add p q => eval c f g p + eval c f g q
  | mul p q => eval c f g p * eval c f g q
  | cut b p => c b (eval c f g p)

@[simp]
def weight : Term T σ → ℕ
  | atom _ | var _ | int _ => 1
  | add p q | mul p q => weight p + weight q
  | cut _ p => weight p

theorem weight_pos (p : Term T σ) : 0 < p.weight := by
  induction p <;> simp only [weight] <;> omega

@[simp]
def numer [Ring R] (d : R) (c : ℝ → R → R) (f : T → R) (g : σ → R) : Term T σ → R
  | atom a => f a
  | var x => g x
  | int n => d * n
  | add p q => d ^ weight q * numer d c f g p + d ^ weight p * numer d c f g q
  | mul p q => numer d c f g p * numer d c f g q
  | cut b p => c b (numer d c f g p)

end Term

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec
