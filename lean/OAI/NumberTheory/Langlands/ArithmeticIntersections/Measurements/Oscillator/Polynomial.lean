module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Variables
public import OAI.NumberTheory.Langlands.OC.Small
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Grade

/-!
## Polynomial estimates for Paper 1 oscillator measurements
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Filter

/-- Our coefficient field is always the algebraic closure of a p-adic field. -/
abbrev Poly (p : ℕ) [Fact p.Prime] (X : Type) := MvPolynomial X (QpBar p)

variable {p : ℕ} [Fact p.Prime] {X : Type}

def weight (b : X → ℝ) (d : X →₀ ℕ) : ℝ := d.sum fun x n ↦ n * b x

/-- Weighted Gauss depth lower bound. -/
def Gauss (b : X → ℝ) (P : Poly p X) (r : ℝ) : Prop :=
  ∀ d, Grade (P.coeff d) (r - weight b d)

/-- A polynomial has coefficients in a given intermediate field. -/
def Defined (E : IntermediateField ℚ_[p] (QpBar p)) (P : Poly p X) : Prop :=
  ∀ d, P.coeff d ∈ E

/-- A family of polynomials at each scale satisfying the component growth
and field-of-definition bounds. -/
structure Tame (s : Scale) (S : s.ι → Set (Poly p X)) : Prop where
  degree : ∃ D : ℕ, ∀ᶠ i in s.U, ∀ P ∈ S i, P.totalDegree ≤ D * s.K i
  grade : ∃ d : ℝ, ∀ᶠ i in s.U, ∀ P ∈ S i, Gauss 0 P (d * s.K i)
  defined : ∀ᶠ E in stages p, ∀ᶠ i in s.U, ∀ P ∈ S i, Defined E P

/-- A polynomial uses variables in a specified set. -/
def Uses (P : Poly p X) (S : Set X) : Prop := ∀ x ∈ P.vars, x ∈ S

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
