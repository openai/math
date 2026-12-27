module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianEuler
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RepresentationTheory.Character


set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P7
open Abelian Filter
open scoped Topology ContDiff ComplexConjugate ComplexOrder

variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module ℂ V]


/-- Euler product of a twist: tensor with the representation
**before** taking inertia invariants. -/
def IsTwist (A : Points K) (τ : Representation ℂ (Galois K) V) (D : EulerProduct K) : Prop :=
  ∀ (v : FinitePrime K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ],
    ¬ ℓ.val ∣ q v → ∀ H : H1 A ℓ, IsFactor v (H.ρ.tprod τ) (D v)

def Nonvanishing : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (A : Points K), A.IsAV →
    EulerOk A ∧
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (τ : Representation ℂ (Galois K) V), IsOpen (τ.ker : Set (Galois K)) →
      (∃! D, IsTwist A τ D) ∧
      ∀ D, IsTwist A τ D → D.Converges ∧
        ∃ f : ℂ → ℂ,
          AnalyticOnNhd ℂ f {s | 1 < s.re} ∧
          (∀ s : ℂ, 3/2 < s.re → Complex.exp (f s) = D.L s) ∧
          Tendsto (fun x : ℝ => f x) atTop (𝓝 0) ∧
          (∀ a : ℝ, 1 < a → ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧
            ∀ s : ℂ, a ≤ s.re → ‖f s‖ ≤ C * (1 + ‖s‖)^k) ∧
          ((∀ g, conj (τ.character g) = τ.character g) →
            ∀ x : ℝ, 1 < x → 0 < Complex.exp (f x))

/-- Trace of geometric Frobenius on inertia invariants,
as read from the Euler polynomial (`IsFactor`). -/
def trace (D : EulerProduct K) (v : FinitePrime K) : ℂ := -(D v).coeff 1

def Cancellation : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (A : Points K), A.IsAV →
  EulerOk A ∧
  ∀ D, IsEuler A D →
  ∀ {G : Type} [Group G] [Finite G]
    (π : Galois K →* G), IsOpen (π.ker : Set (Galois K)) →
  ∀ b : G → ℂ, (∀ g h, b (g * h * g⁻¹) = b h) →
  ∀ (φ : FinitePrime K → Galois K), (∀ v, ∃ w : Prolong v, w.Arithmetic (φ v)) →
  ∀ (U : Set (FinitePrime K)), Uᶜ.Finite →
  ∀ (J : Set ℝ), IsCompact J →
  ∀ ε : ℝ, 0 < ε →
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ → Function.support ψ ⊆ J →
      ∀ L : ℝ, 0 ≤ L →
        (∀ j : ℕ, j ≤ k → (∫ x, ‖iteratedDeriv j ψ x‖^2) ≤ L^2) →
      ∀ X : ℝ, 2 ≤ X →
        ∃ z : ℂ,
          HasSum (U.indicator fun v =>
            (Real.log (q v) : ℂ) / q v * trace D v * b (π (φ v)) *
              ψ (Real.log (q v / X))) z ∧
          ‖z‖ ≤ C * X ^ ε * L

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P7
