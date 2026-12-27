module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern.Pattern
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceComponent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.RegularLaw


set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern

open Abelian Filter MeasureTheory
open scoped ContDiff

variable {K : Type} [Field K] [NumberField K]

/-- The component field of the monodromy group. -/
def Kc {n : Type} [Fintype n] [DecidableEq n] {M : Subgroup (GL n ℂ)}
    (j : Galois K →* M) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.fixedField
    ((component M).comap (M.subtype.comp j))

/-! ### Uniform estimate for twists -/

/-- No cyclotomic subcharacter. -/
def NoWeight (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (V : Rho (Galois K)) : Prop :=
  ∀ (r : ℕ) (v : V), (∀ g, V.ρ g v = cyclo K ℓ g ^ r • v) → v = 0

/-- Smoothed prime sum omitting primes R. -/
def smoothed (F : Frame K) (X : ℝ) (ψ : ℝ → ℂ)
    (R : Finset Nat.Primes) (c : F.V → ℂ) : ℂ :=
  ∑ᶠ v ∈ {v | F.p v ∉ R},
    (Sums.weight (F.q v) : ℂ) * c v * ψ (Sums.logAt X (F.q v))

/-- Twist estimate, allowing any finite changes to the fixed coefficients
before twisting and masking. There is no need to specify fixed omissions:
enlarge R by any fixed finite set of primes to accommodate twists unramified
outside R and that set (decrease β, take X sufficiently large). These
operations do not affect the sums for large X. -/
def UniformTwist (F : Frame K) : Prop :=
  ∀ (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (E : IntermediateField ℚ ℂ)
      (h : ℕ) (V : Rho (Galois K)),
  IsPure F ℓ E h V → V.Semisimple →
  ∀ c : F.V → ℂ,
  (∀ᶠ v in cofinite, V.char (F.frob v) =
    (((F.q v : ℝ) ^ ((h : ℝ)/2) : ℝ) : ℂ) * c v) →
  ∀ m : ℕ, 0 < m →
  ∀ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
  ∀ ε > (0:ℝ), ∃ β > (0:ℝ),
    ∀ᶠ X in atTop, ∀ R, cost R ≤ X^β →
    ∀ θ : Galois K →* ℂ,
      (∀ g, θ g ^ m = 1) → IsOpen (θ.ker : Set (Galois K)) →
      NoWeight ℓ (V.twist θ) →
      (∀ v, F.p v ∉ R → F.inertia v ≤ θ.ker) →
        ‖smoothed F X ψ R (fun v => c v * θ (F.frob v))‖ ≤ X ^ (-1/2 + ε)

/-- Simultaneous prescriptions, quotient, symbol conclusions, and the
underlying uniform twist estimate. -/
structure Goal (F : Framing) : Prop where
  simultaneous
    {K : Type} [Field K] [NumberField K]
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    {n : Type} [Fintype n] [DecidableEq n]
    {M : Subgroup (GL n ℂ)} (j : Galois K →* M)
    {S : Type} [TopologicalSpace S] [MeasurableSpace S]
    (x : (F K).V → S) (μ : Measure S) :
    RegularLaw (F K) ℓ j x μ → Simultaneous (F K) (Kc j) x μ

  quadratic
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    {n : Type} [Fintype n] [DecidableEq n]
    {M : Subgroup (GL n ℂ)} (j : Galois ℚ →* M)
    {S : Type} [TopologicalSpace S] [MeasurableSpace S]
    (x : (F ℚ).V → S) (μ : Measure S) :
    RegularLaw (F ℚ) ℓ j x μ →
    Quadratic (F ℚ) (Kc j) x μ ∧ FirstFamily (F ℚ) (Kc j)

  twist (K : Type) [Field K] [NumberField K] : UniformTwist (F K)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern
