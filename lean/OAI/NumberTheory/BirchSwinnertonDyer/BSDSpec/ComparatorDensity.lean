module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.StatementsDensity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Relative
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.DensityImpl.DensityImpl

/-!
# Chebotarev and natural density among rational primes
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory BSD

namespace BSDSpec

theorem arithFrob_iff (p : Nat.Primes) (σ : GalAbs ℚ) :
    ArithFrob p σ ↔ ∃ g, ∃ i ∈ (ratPlace p).inertia,
      σ = g * (i * (ratPlace p).arithFrob) * g⁻¹ := by
  exact DensityImpl.arithFrob_iff p σ

theorem hasPrimeDensity_of_frobOver
    {K : Type} [Field K] [NumberField K] [Places K] [Algebra ℚ K] [IsGalois ℚ K]
    {s : Set Nat.Primes} {S : Set Gal(K/ℚ)}
    (h : ∀ᶠ v : FPlace K in cofinite, v.frobOver ℚ ∈ S ↔ v.p ∈ s) :
    HasPrimeDensity s ((S.ncard : ℝ) / Module.finrank ℚ K) := by
  exact DensityImpl.finite_test_any h

theorem HasPrimeDensity.infinite {s : Set Nat.Primes} {r : ℝ}
    (h : HasPrimeDensity s r) (hr : r ≠ 0) :
    s.Infinite := by
  exact DensityImpl.infinite h hr

theorem arithFrob_of_clopen {s : Set Nat.Primes} {S : Set (GalAbs ℚ)}
    (hc : IsClopen S)
    (h : ∀ᶠ p in cofinite, ∀ g, g * (ratPlace p).arithFrob * g⁻¹ ∈ S ↔ p ∈ s) :
    ∀ᶠ p in cofinite, ∀ σ, ArithFrob p σ → (σ ∈ S ↔ p ∈ s) := by
  exact DensityImpl.arithFrob_of_clopen hc h

theorem isChebotarev_of_clopen {s : Set Nat.Primes} {S : Set (GalAbs ℚ)}
    (hc : IsClopen S)
    (h : ∀ᶠ p in cofinite, ∀ g, g * (ratPlace p).arithFrob * g⁻¹ ∈ S ↔ p ∈ s) :
    IsChebotarev s := by
  exact DensityImpl.isChebotarev_of_clopen hc h

theorem hasPrimeDensity_of_clopen
    [MeasurableSpace (GalAbs ℚ)] [BorelSpace (GalAbs ℚ)]
    (μ : Measure (GalAbs ℚ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {s : Set Nat.Primes} {S : Set (GalAbs ℚ)}
    (hc : IsClopen S)
    (h : ∀ᶠ p in cofinite, ∀ g, g * (ratPlace p).arithFrob * g⁻¹ ∈ S ↔ p ∈ s) :
    HasPrimeDensity s (μ.real S) := by
  exact DensityImpl.hasPrimeDensity_of_clopen μ hc h

theorem quotient_weight
    {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H]
    [Finite H] [DiscreteTopology H]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (f : G →ₜ* H) (hf : Function.Surjective f) (T : Set H) :
    μ.real (f ⁻¹' T) = T.ncard / (Nat.card H : ℝ) := by
  exact DensityImpl.weight μ f hf T

end BSDSpec

end OAI.NumberTheory.BirchSwinnertonDyer
