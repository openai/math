module

public import OAI.NumberTheory.ABC.Rational.Base
public import OAI.NumberTheory.ABC.Rational.Form
public import OAI.NumberTheory.ABC.Rational.Saving
public import Mathlib.Data.Fintype.Option

/-!
# Statement for the arithmetic of the probes (§§4.2–3)

This interface packages the arithmetic estimates for a *single* bad
triple, with only a finite range of choices for its form. To use it on
a list, take a sublist with constant code (digit counts).

The certificate condition for the obstruction isn't included here:
it will be proved separately for the explicit Taylor-coefficient
matrices `Form.S`, assuming evaluations give the triple as specified
below, plus a suitable target.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

namespace Param
variable (P : Param)

/-- Records digit counts minus one for each factor. -/
abbrev Code : Type := Fin 3 → Fin P.E → Fin (P.k + 1)

/-- Variables: base and digits for each factor.
We pad to fixed length independently of the code. -/
abbrev Axis : Type := Option (Fin 3 × Fin P.E × Fin (P.k + 1))

/-- Ordinary Taylor order for probe columns. -/
def J (T : ℕ) : ℕ := ⌊P.rho * T⌋₊

/-- Row/column dimension and aspect bounds, for any code. -/
structure Fits (F : Form P.Axis P.E) (T : ℕ) : Prop where
  row : Fintype.card (F.Row P.eps T (P.J T)) ≤ T ^ (P.k ^ 5)
  col : Fintype.card (Mon P.Axis (P.J T)) ≤ T ^ (P.k ^ 5)
  aspect : Real.log (Fintype.card (F.Row P.eps T (P.J T))) ≤
    (P.k : ℝ)^5 + Real.log (Fintype.card (Mon P.Axis (P.J T)))

/-- The form and point recover a triple and yield a saving. -/
structure Encodes (F : Form P.Axis P.E) (z : P.Axis → ℤ) (t : Triple) : Prop where
  small : ∀ x, |(z x : ℝ)| ≤ Real.exp (2 * t.H / P.k)
  eval_entry : ∀ ℓ, eval z (F.a ℓ) = t.val ℓ
  good : ∀ T : ℕ, P.k ^ 2 ≤ T →
    GoodProbe (1 / (P.s : ℝ) * (T * t.H)) (T * t.H)
      (F.S P.eps T (P.J T) z)

end Param

/-- Arithmetic probes for bad triples. -/
def ProbeLemma : Prop :=
  ∀ P : Param, Fintype.card P.Axis ≤ P.k ^ 2 ∧
    ∃ F : P.Code → Form P.Axis P.E,
      (∀ c (T : ℕ), P.k ^ 2 ≤ T → P.Fits (F c) T) ∧
      ∀ t, P.Bad t → ∃ c z, P.Encodes (F c) z t

end OAI.NumberTheory.ABC.Rational
