module

public import OAI.NumberTheory.Langlands.FiniteRS.Gamma
public import OAI.NumberTheory.Langlands.FiniteRS.Usc
public import OAI.NumberTheory.Langlands.MerUnits.LocalFinite
public import OAI.NumberTheory.Langlands.MerUnits.Exponent
public import OAI.NumberTheory.Langlands.AddCharacter.Conductor

/-!
# Local nonarchimedean Rankin–Selberg factors

Pair L by the segment formula (P6 `pu:segments`, `pu:product`),
ε by γ. Thus no independent gcd characterization is needed. This applies throughout to arbitrary irreducibles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open BZ

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Euler roots for a segment pair. -/
def segRoots (s t : Seg K) : Multiset ℂ :=
  (Multiset.range (min s.ht t.ht + 1)).bind fun j =>
    (uscRoots s.base t.base).val.map
      ((resCard K : ℂ) ^ (-(s.exp + t.exp + ((s.ht : ℂ) + t.ht)/2 - j)) * ·)

/-- Euler roots of the Rankin–Selberg L-factor of any two irreducibles. -/
def pairRoots (π τ : Irr K) : Multiset ℂ :=
  π.blocks.bind fun s => τ.blocks.bind (segRoots s)

/-- Rankin–Selberg L-factor of any two irreducibles. -/
def pairL (π τ : Irr K) : MerUnits :=
  .ofRoots (resCard K) (pairRoots π τ)

/-- Rankin–Selberg epsilon-factor of any two irreducibles.
As throughout, this is intended only for ψ ≠ 1. -/
def pairEpsilon (ψ : AddCharacter K) (π τ : Irr K) : MerUnits :=
  pairGamma ψ π τ * pairL π τ / (pairL π.dual τ.dual).reflect 1

lemma pairGamma_eq (ψ : AddCharacter K) (π τ : Irr K) :
    pairGamma ψ π τ = pairEpsilon ψ π τ * (pairL π.dual τ.dual).reflect 1 / pairL π τ := by
  rw [pairEpsilon, div_mul_cancel, mul_div_cancel_right]

/-- Rankin–Selberg conductor exponent: degree wrt a level-zero additive character. -/
def pairConductor (π τ : Irr K) : ℤ :=
  let ψ : AddCharacter K := Classical.epsilon fun ψ => ψ ≠ 1 ∧ ψ.conductor = 0
  (pairEpsilon ψ π τ).monDegree (resCard K)

end OAI.NumberTheory.Langlands.FiniteRS
