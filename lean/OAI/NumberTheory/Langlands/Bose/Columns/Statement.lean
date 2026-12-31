module

public import OAI.NumberTheory.Langlands.Bose.Basic
public import OAI.NumberTheory.Langlands.Tensor.Law
public import OAI.NumberTheory.Langlands.Tensor.ByScore
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The Bose column formula

Paper VII, Wv:bose:formula (incl. Wv:bose:lift).

* Arbitrary positive-dimensional finite-dimensional Euclidean placement;
  finite lists (indexed by any finite types) over any field.
* Exact case: trivial tariff (so the determinant condition is automatic).
* More generally any nonarchimedean tariff, assuming every nonzero maximal
  minor is a unit for its absolute value. In particular covers thermal when
  measurements are integral with matroid preserved under reduction.

`Bose.Columns.formula` (final theorem) in `Formula.lean`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Bose.Columns
open Tensor MeasureTheory

variable {E K I J : Type} [Field K] [Fintype I] [Fintype J]
    (o : I → AffineEnd E) (a : J → AffineEnd E) (L : J → I → K)

abbrev Word (I J : Type) (n : ℕ) := (I → Fin n) × (J → Fin n)

def format (n : ℕ) : Format E (Word I J n) :=
  .prod (.pi fun i => .single (o i).1) (.pi fun j => .single (a j).1)

open MvPolynomial in
def entry (n : ℕ) (w : Word I J n) : K :=
  (∏ j, (∑ i, L j i • X i) ^ (w.2 j).val : MvPolynomial I K).coeff
    (Finsupp.equivFunOnFinite.symm (fun i => (w.1 i).val))

def fee (n : ℕ) : I ⊕ J → Word I J n → ℝ :=
  Sum.elim (fun i w => -((w.1 i).val * (o i).2))
    (fun j w => (w.2 j).val * (a j).2)

/-- Price for letters `0, …, n-1`. -/
def finitePrice (p : Price E K) (n : ℕ) : EReal :=
  ByScore.price p (format o a n) (entry L n) (fee o a n)

/-- If `q=0`, countable alphabet: sup over finite caps.
Otherwise truncated case; all legs `0, …, q-1`. -/
def price (p : Price E K) (q : ℕ) : EReal :=
  if q = 0 then ⨆ n, finitePrice o a L p (n+1) else finitePrice o a L p q

variable [DecidableEq I]

def coord (i : I) (k : I) : K := if k = i then 1 else 0

def matrix (D : I → I ⊕ J) : Matrix I I K :=
  .of fun k i => (D i).elim coord L k

open Classical in
def bases : Finset (I → I ⊕ J) :=
  Finset.univ.filter fun D => (matrix L D).det ≠ 0

theorem mem_bases {D} : D ∈ bases L ↔ (matrix L D).det ≠ 0 := by simp [bases]

theorem bases_nonempty : (bases L).Nonempty := by
  have : matrix L Sum.inl = 1 := by ext k i; simp [matrix, coord, Matrix.one_apply]
  exact ⟨Sum.inl, by simp [mem_bases, this]⟩

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def integrand (z : E) : ℝ :=
  (bases L).sup' (bases_nonempty L)
    (fun D => ∑ i, aff ((D i).elim o a) z)
  - ∑ i, aff (o i) z

open scoped RealInnerProductSpace

def optionValue (q : ℕ) (t : ℝ) :=
  if q = 0 then -Real.log (1 - Real.exp (-t))
  else Real.log (∑ i ∈ Finset.range q, Real.exp (i * (-t)))

variable [MeasurableSpace E]

def identities (q : ℕ) (μ : Measure E) :=
  μ {0} = 0 ∧
  ∀ (v : E), ‖v‖ = 1 → ∀ (t : ℝ), (q = 0 → 0 < t) →
    Integrable (fun z => max (⟪v, z⟫ - t) 0) μ ∧
    ∫ z, max (⟪v, z⟫ - t) 0 ∂μ = optionValue q t

def Formula : Prop :=
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (q : ℕ),
    ∃! μ : Measure E, identities q μ) ∧
  ∀ {E K I J : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (o : I → AffineEnd E) (a : J → AffineEnd E) (L : J → I → K)
    (p : Price E K) (τ : Tariff K) (q : ℕ),
  p.Law τ → τ.side = 0 → (∀ x y, p.gap τ x y = dist x y) →
  (q = 0 ∨ ∃ ℓ e : ℕ, ℓ.Prime ∧ CharP K ℓ ∧ q = ℓ ^ e) →
  (q = 0 → ∀ j i, L j i ≠ 0 → (a j).2 < (o i).2) →
  (∀ D ∈ bases L, τ.abs (matrix L D).det = 1) →
  ∀ μ, identities q μ →
  Integrable (integrand o a L) μ ∧
  price o a L p q = ↑(∫ z, integrand o a L z ∂μ)

end OAI.NumberTheory.Langlands.Bose.Columns
