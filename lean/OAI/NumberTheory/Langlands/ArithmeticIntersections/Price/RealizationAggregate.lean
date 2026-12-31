module

public import OAI.NumberTheory.Langlands.ExplicitArtinDefs
public import OAI.NumberTheory.Langlands.IsWeilTest.WeilTestDefs
public import OAI.NumberTheory.Langlands.Place.Weight
public import OAI.NumberTheory.Langlands.CompactURep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Coeff
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.Algebra.BigOperators.Expect

/-!
# Aggregated Artin explicit formula (statement)

Combine all characters on a test that can depend on the group variable.
On the local side at 0, the conductor term divides into a root-discriminant
term and contacts; contacts included at `j = 0` with the ordinary prime terms.
-/

@[expose] public noncomputable section

open NumberField
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
local notation "G" => Gal(K/ℚ)

/-- Character test. -/
def modeTest (a : G → ℝ → ℂ) (ρ : UDual G) (x : ℝ) : ℂ :=
  𝔼 g, conj (ρ.char g) * a g x

/-- Archimedean term (both halves). -/
def aggArch (c : G) (a : G → ℝ → ℂ) : ℝ :=
  (archDist 0 (a 1) + archDist 1 (a 1)).re +
    𝔼 σ : G, (archDist 0 (a (σ * c * σ⁻¹)) - archDist 1 (a (σ * c * σ⁻¹))).re

/-- Contacts row. -/
def aggRow (v : FinPlace K) (a : G → ℝ → ℂ) (j : ℤ) : ℝ :=
  let t := j * logPrime v.p
  ∑ g : G, coeff v j 1 g * Real.exp (-t / 2) * (a g t).re

/-- Aggregated explicit formula for Hermitian tests. -/
structure Aggregate (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] : Prop where
  formula {φ : K →+* ℂ} {c : Gal(K/ℚ)} (hc : ComplexEmbedding.IsConj φ c)
    {a : Gal(K/ℚ) → ℝ → ℂ} (ha : ∀ g, IsWeilTest (a g))
    (hh : ∀ g x, a (g⁻¹) (-x) = conj (a g x)) :
    ∑' ρ : UDual Gal(K/ℚ), (artinExplicit ρ.char).trace (modeTest a ρ) =
      ↑(aggArch c a - Real.log (rootDiscr K) * (a 1 0).re +
        ∑' v : FinPlace K, (Place.finite v).weight * ∑' j : ℤ, aggRow v a j : ℝ)
  finite {a : Gal(K/ℚ) → ℝ → ℂ} (ha : ∀ g, HasCompactSupport (a g)) :
    {vj : FinPlace K × ℤ | aggRow vj.1 a vj.2 ≠ 0}.Finite

/-- Theorem: aggregated Artin data. -/
class AggregateTheory : Prop where
  aggregate (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] : Aggregate K

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
