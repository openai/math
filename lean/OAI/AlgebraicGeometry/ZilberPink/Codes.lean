module

public import OAI.NumberTheory.Transcendence.Eff.ExternalDefs
public import OAI.NumberTheory.Transcendence.Geo.An.CP
public import Mathlib.Computability.Partrec
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Finite equations over the algebraic numbers

Each complex coefficient is encoded by two real algebraic numbers. A real
number is specified by a rational polynomial and a rational isolating
interval. Invalid codes decode to zero.

A formula is a finite disjunction of conjunctions of vanishing and
nonvanishing tests. Projective points are tested on the representative
whose first nonzero coordinate is one. An output entry describes the
embedded optimum, its defect and its embedded special closure.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Analytic AlgebraicGeometry.PSpace

abbrev FormulaCode := List (List (PolyCode ComplexCode × Bool))

abbrev ListCode := List (FormulaCode × ℕ × FormulaCode)

namespace FormulaCode

/-- Decoding as a disjunction of conjunctions. -/
def affine (n : ℕ) (φ : FormulaCode) : Set (Fin n → ℂ) :=
  {x | ∃ c ∈ φ, ∀ t ∈ c, MvPolynomial.aeval x (decodePoly decodeComplex n t.1) = 0 ↔ t.2 = true}

/-- The first nonzero coordinate is 1. -/
def Normalized {n : ℕ} (x : Fin n → ℂ) : Prop :=
  ∃ i, x i = 1 ∧ ∀ j, j < i → x j = 0

/-- The set of projective points satisfying the encoded formula. Parameter
`n` counts coordinates. -/
def projective (n : ℕ) (φ : FormulaCode) : Set (CP (Fin n)) :=
  {p | ∃ x ∈ φ.affine n, Normalized x ∧ Rep p x}

end FormulaCode

/-- Output decoding. Parameter `n` counts coordinates. -/
def ListCode.projective (n : ℕ) (l : ListCode) :
    List (Set (CP (Fin n)) × ℕ × Set (CP (Fin n))) :=
  List.map (fun (y,d,z) => (FormulaCode.projective n y,d,FormulaCode.projective n z)) l

end OAI.AlgebraicGeometry.ZilberPink
