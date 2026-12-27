module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Crystal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Region
public import Mathlib.Analysis.Meromorphic.Order

/-!
# Prescribing a log absolute value by the Euler half-plane
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter MeasureTheory InnerProductSpace Real Metric
open scoped Topology ENNReal

namespace BSDSpec.Ports

/-- A crystalline potential matching a function given on the half-plane. -/
structure Fits (P : ℂ → ℝ) (L : ℂ → ℂ) (σ : ℝ) : Prop where
  crystal : Crystal P
  analytic : AnalyticOnNhd ℂ L {z | σ < z.re}
  nonzero : ∀ z, σ < z.re → L z ≠ 0
  identity : P =ᵐ[volume.restrict {z | σ < z.re}] fun z => log ‖L z‖

/-- Properties of fitted potentials. -/
structure Fitting : Prop where
  /-- Harmonic representative off a locally finite exceptional set,
  finite on chart O. Match holds pointwise. -/
  exceptional {P L σ} : Fits P L σ →
    ∃ (E : Set ℂ) (p : ℂ → ℝ),
      (∀ K, IsCompact K → (K ∩ E).Finite) ∧
      (rightChart ∩ E).Finite ∧
      HarmonicOnNhd p Eᶜ ∧
      P =ᵐ[volume] p ∧
      ∀ z, σ < z.re → z ∉ E ∧ p z = log ‖L z‖
  /-- Unique in local L¹. -/
  unique {P Q L σ} : Fits P L σ → Fits Q L σ → P =ᵐ[volume] Q
  /-- Therefore in taking quotients we can restrict to the
  common half-plane. -/
  mono {P L σ τ} : Fits P L σ → σ ≤ τ → Fits P L τ
  /-- Quotients (any finite list, arbitrary integer multiplicities). -/
  quotient {ι : Type} [Fintype ι] {P : ι → ℂ → ℝ} {L : ι → ℂ → ℂ} {σ} :
    (∀ i : ι, Fits (P i) (L i) σ) →
    ∀ m : ι → ℤ, Fits (∑ i, (m i : ℝ) • P i) (fun z => ∏ i, L i z ^ m i) σ
  /-- Identity persists on meromorphic continuation to any domain.
  The divisor gives the atoms there. -/
  persists {P L σ} : Fits P L σ →
    ∀ {U : Set ℂ}, IsOpen U → IsConnected U →
    ∀ {F}, MeromorphicOn F U →
    ∀ {z}, z ∈ U → σ < z.re → F =ᶠ[𝓝 z] L →
      P =ᵐ[volume.restrict U] (fun w => log ‖F w‖) ∧
      ∀ w ∈ U, meromorphicOrderAt F w ≠ ⊤ ∧
        ∀ r v, Central P w r v → r = (meromorphicOrderAt F w).untop₀

end BSDSpec.Ports

end OAI.NumberTheory.BirchSwinnertonDyer
