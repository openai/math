module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralDefs
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Spectral cuts for the wave Floquet principle

Definitions for [V, E2]. Use `outerProj A 1` for the unstable projection;
it includes neutral multipliers.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A power of `A` splits a compact term, leaving a term of small norm.
I.e. essential spectral radius less than `r`. -/
structure QuasiCompact (A : E →L[ℂ] E) (r : ℝ) : Prop where
  pos : 0 < r
  split : ∃ (n : ℕ) (K : E →L[ℂ] E), 0 < n ∧ IsCompactOperator K ∧ ‖A ^ n - K‖ < r ^ n

/-- A net of operators converging strong-star, with a common power
splitting with margin. The compact term is fixed (if given a varying
compact term continuous in norm, freeze it). -/
structure QuasiCompactAt {ι : Type*} (A : ι → E →L[ℂ] E) (l : Filter ι)
    (B : E →L[ℂ] E) (r : ℝ) : Prop where
  pos : 0 < r
  strongStar : StrongStarAt A l B
  split : ∃ (n : ℕ) (K : E →L[ℂ] E) (c : ℝ), 0 < n ∧ IsCompactOperator K ∧
    c < r ^ n ∧ ‖B ^ n - K‖ ≤ c ∧ (∀ᶠ i in l, ‖A i ^ n - K‖ ≤ c)

/-- A separating radius. -/
structure CircleGap (A : E →L[ℂ] E) (r : ℝ) : Prop where
  pos : 0 < r
  mem : ∀ z : ℂ, ‖z‖ = r → z ∈ resolventSet ℂ A

/-- Spectral projection onto the outer spectrum (modulus ≥ r),
by resolvent integration at a separating radius near and below r.
Use when `CircleGap A r` or `QuasiCompact A r`. -/
def outerProj (A : E →L[ℂ] E) (r : ℝ) : E →L[ℂ] E :=
  limUnder (𝓝[<] r) fun s =>
    1 - ((2 * Real.pi * Complex.I : ℂ)⁻¹) • circleIntegral (resolvent A) 0 s

/-- Inverse on the outer spectrum, zero on the inner. -/
def outerInv (A : E →L[ℂ] E) (r : ℝ) : E →L[ℂ] E :=
  limUnder (𝓝[<] r) fun s =>
    -(((2 * Real.pi * Complex.I : ℂ)⁻¹) •
      circleIntegral (fun z => z⁻¹ • resolvent A z) 0 s)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
