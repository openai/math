module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Pitch
public import Mathlib.Probability.ConditionalProbability


set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir

open Set MeasureTheory Filter
open scoped Topology

open Abelian

/-- One projected object with its spectrum. Examples include an
ordinary abelian variety over ℚ (identity projector). See
`Sonar.Signal` (`Explicit`) for existence and uniqueness of the Euler
product and spectrum for any abelian variety and projector. -/
structure Voice where
  A : Points ℚ
  av : A.IsAV
  e : A.Coeff
  idem : IsIdempotentElem e
  D : EulerProduct ℚ
  proj : IsProj A e D
  m : ℂ → ℝ
  marks : Marks D m

/-- Spectrum of a formal linear combination. -/
def mix {I : Type} [Fintype I] (X : I → Voice) (a : I → ℂ) (z : ℂ) : ℂ :=
  ∑ i, a i * (X i).m z

section

variable (P : Profile) (q : Pitch) (ρ : ℂ → ℂ)

def term (u y : ℝ) (z : ℂ) : ℂ :=
  ρ z * K P q u (z - Complex.I * y)

/-- Full reading. -/
def Z (u y : ℝ) : ℂ := ∑' z, term P q ρ u y z

/-- Restricted reading with taper χ. -/
def read (χ : ℂ → ℝ) (u y : ℝ) : ℂ :=
  ∑' z, χ (z - Complex.I * y) * term P q ρ u y z

end

/-- Uniform ordinate (use H > 0). -/
def ordinates (T H : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond volume (Icc T (T+H))

/-- Absolute exponential rate. -/
def rate : ℝ := 1/1000000

/-- **Localization estimate** on the discarded part. Majorant
independent of taper, even allowing independent shifts pole by pole
(i.e. pays for the supremum). -/
def Localizes (P : Profile) (ρ : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ᶠ T in atTop,
    ∀ H ∈ Icc (Real.log T) T,
    ∀ q : Pitch, q.Valid →
    ∀ B : ℝ, 1 ≤ B →
    let E := Real.exp (-rate*q.D) + Real.exp (-rate*B)
    ∃ A : ℝ → ℝ,
      Measurable A ∧ Integrable A (ordinates T H) ∧
      (∫ y, A y ∂ordinates T H) ≤ C * (Real.log T / q.L) * Real.sqrt q.D * E ∧
      ∀ y ∈ Icc T (T+H),
        A y ≤ C * ((Real.log T)^2 / Real.sqrt q.D) * E ∧
        ∀ χ, q.Taper B χ → ∀ S : Finset ℂ, ∀ u : ℂ → ℝ, (∀ z, u z ∈ q.range) →
          ∑ z ∈ S, (1 - χ (z - Complex.I * y)) * ‖term P q ρ (u z) y z‖ ≤ A y

/-- Localization and regularity. From discreteness and left
support it follows that the restricted reading uses only a
finite sum, in the prescribed box (width B/L, half-height w). -/
structure Localized (P : Profile) (ρ : ℂ → ℂ) : Prop where
  discrete : ∀ E : Set ℂ, IsCompact E → (E ∩ Function.support ρ).Finite
  left : ∀ z, ρ z ≠ 0 → z.re ≤ 0
  estimate : Localizes P ρ
  full : ∀ q : Pitch, q.Valid → ∀ u ∈ q.range,
    (∀ y, Summable (term P q ρ u y)) ∧ Continuous (Z P q ρ u)
  restricted : ∀ q : Pitch, q.Valid → ∀ u ∈ q.range,
    ∀ B : ℝ, 1 ≤ B → Continuous (read P q ρ (q.tent B) u)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir
