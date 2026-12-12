module

public import OAI.NumberTheory.Transcendence.Eff.ExternalDefs


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

variable {K F : Type} [Field K] [Field F]

/-- Numerator and denominator. A zero denominator gives zero. -/
abbrev RatCode := ℤ × ℕ

def RatCode.val (q : RatCode) : ℚ :=
  OAI.NumberTheory.Transcendence.Effective.decodeRat q

/-- Rational polynomial; coefficients from constant term up. -/
abbrev Coeff := List RatCode

def Coeff.val (q : Coeff) : Polynomial ℚ :=
  OAI.NumberTheory.Transcendence.Effective.decodeCoeff q

/-- Evaluate as polynomial (intended at the image of the chosen primitive element). -/
def Coeff.eval (q : Coeff) (β : F) : F :=
  q.foldr (fun r y => r.1 / (r.2 : F) + β * y) 0

def Coeff.Represents (q : Coeff) [CharZero K] (α : K) : Prop :=
  q.val = minpoly ℚ α ∧ IntermediateField.adjoin ℚ {α} = ⊤

/-- Sum of terms over the number field. Each term consists of
a list of variable indices (repeated for powers), followed by a coefficient.
Variables numbered from zero; a missing variable is read as zero. -/
abbrev Poly := List (List ℕ × Coeff)

def Poly.val (p : Poly) (α : K) (n : ℕ) : MvPolynomial (Fin n) K :=
  OAI.NumberTheory.Transcendence.Effective.decodePoly (Coeff.eval · α) n p

def Poly.eval (p : Poly) (β : F) (xs : List F) : F :=
  (p.map fun z => z.2.eval β * (z.1.map (fun i => xs[i]?.getD 0)).prod).sum

/-- Clause of a recipe:
* number of auxiliary variables;
* equations;
* inequations;
* output polynomials.

Polynomials take as arguments the inputs followed by the auxiliaries. -/
abbrev Clause := ℕ × List Poly × List Poly × List Poly

def Clause.eval (c : Clause) (β : F) (xs : List F) : Set (List F) :=
  {zs | ∃ ys : List F, ys.length = c.1 ∧
    (∀ p ∈ c.2.1, p.eval β (xs ++ ys) = 0) ∧
    (∀ p ∈ c.2.2.1, p.eval β (xs ++ ys) ≠ 0) ∧
    zs = c.2.2.2.map (Poly.eval · β (xs ++ ys))}

/-- Finite union of clauses. -/
abbrev Recipe := List Clause

def Recipe.eval (r : Recipe) (β : F) (xs : List F) : Set (List F) :=
  {zs | ∃ c ∈ r, zs ∈ c.eval β xs}

end OAI.NumberTheory.EffectiveVojta
