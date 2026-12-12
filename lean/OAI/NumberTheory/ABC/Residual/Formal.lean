module

public import OAI.NumberTheory.ABC.Witt.Defs
public import OAI.NumberTheory.ABC.Witt.AxisPowers
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Removing the powers on independent variables

We will represent the jets in §4.5 by first expanding on a family
of independent Witt variables, truncating in an increment, and removing
a common monomial, all before substituting digits. This ordering
also occurs in the proof of `branch:result` in §15 of the manuscript,
where it is useful to control weights across root manipulations.

Here are the definitions of the expansion `formal` and the remainder
`residual` after truncating and dividing.

In detail:

* `formal p e f` evaluates the auxiliary polynomial (written in the
  coordinates for one direction) at `((∏ᵢ Gᵢ ^ eᵢ) + Δ, Y)` with
  independent variables for `Gᵢ`, `Δ`, `Y`.
* We keep terms up to weight `r = ρD` in `Δ`. When substituting,
  higher terms will make no contribution to the desired jets.
  In two of the directions we plug in `Δ = 0` anyway.
* By stability and the direction hypotheses, each kept term contains
  `∏ᵢ (Gᵢ)₀ ^ (b i)`, with `b` here the full order to be removed,
  `b_e * P` in the manuscript. It's crucial to divide by this
  monomial before substituting; this controls degrees for the residual
  with no primality or exact-degree requirement on the substituted
  polynomials.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Residual

open OAI.NumberTheory.ABC.Witt MvPolynomial

/-- Variable indices for the expansion. -/
inductive Var (ι : Type*)
  | factor (i : ι)
  | inc
  | other

variable {s : ℕ} {ι R : Type*}

namespace Var

/-- Specify the variables. -/
def assign (g : ι → R) (inc other : R) : Var ι → R
  | .factor i => g i
  | .inc => inc
  | .other => other

/-- Slot-zero index of a factor. -/
def base [NeZero s] (i : ι) : Var ι × Fin s := (.factor i, 0)

end Var

/-- Weight in the increment. -/
def incWt (p : ℕ) : Var ι × Fin s → ℝ :=
  scaledWt p (Var.assign 0 1 0)

variable (p : ℕ) [Fact p.Prime] [Fintype ι] [CommRing R]

/-- Formal expansion on independent variables. -/
def formal (e : ι → ℕ) (f : WP (Fin 2) s R) : WP (Var ι) s R :=
  waeval (p := p)
    ![(∏ i, wx (.factor i) ^ e i) + wx .inc, wx .other] f

/-- The kept part of that expansion. -/
def kept (r : ℝ) (e : ι → ℕ) (f : WP (Fin 2) s R) : WP (Var ι) s R :=
  keep (fun m => Finsupp.weight (incWt p) m ≤ r) (formal p e f)

/-- Residual in the independent variables. -/
def residual [NeZero s] (r : ℝ) (e b : ι → ℕ) (f : WP (Fin 2) s R) :
    WP (Var ι) s R :=
  divAxes (kept p r e f) Var.base b

end OAI.NumberTheory.ABC.Residual
