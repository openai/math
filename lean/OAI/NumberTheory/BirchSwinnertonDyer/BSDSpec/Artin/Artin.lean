module
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Invariants


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open NumberField MeasureTheory
open scoped ContDiff ComplexConjugate

namespace BSDSpec.Artin

abbrev G (K : Type) [Field K] := Gal(AlgebraicClosure K/K)
abbrev FinitePrime (K : Type) [Field K] [NumberField K] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 K)

variable {K : Type} [Field K] [NumberField K]

def q (v : FinitePrime K) := v.asIdeal.absNorm

/-- A place above `v` (with fixed normalization of absolute value). -/
structure Prolong (v : FinitePrime K) where
  abs : AbsoluteValue (AlgebraicClosure K) ℝ
  nonarch : IsNonarchimedean abs
  above (x : K) : abs (algebraMap _ _ x) ≤ 1 ↔ (v.valuation K) x ≤ 1
  normalization : ∀ p : Nat.Primes, p.val ∣ q v → abs p.val = (p.val : ℝ)⁻¹

def inertia {v : FinitePrime K} (w : Prolong v) (σ : G K) : Prop :=
  (∀ x, w.abs (σ x) = w.abs x) ∧
  ∀ x, w.abs x ≤ 1 → w.abs (σ x - x) < 1

def arithmetic {v : FinitePrime K} (w : Prolong v) (σ : G K) : Prop :=
  (∀ x, w.abs (σ x) = w.abs x) ∧
  ∀ x, w.abs x ≤ 1 → w.abs (σ x - x ^ q v) < 1

def conjugation (v : InfinitePlace K) (σ : G K) : Prop :=
  ∃ j : AlgebraicClosure K →+* ℂ,
    (∀ x : K, ‖j (algebraMap _ _ x)‖ = v x) ∧ (∀ x, j (σ x) = conj (j x))

variable {V : Type} [AddCommGroup V] [Module ℂ V]

section
variable (ρ : Representation ℂ (G K) V)

def OpenKernel : Prop := IsOpen (ρ.ker : Set (G K))

def a := Module.finrank ℂ ρ.invariants

/-- All Euler and Gamma factors, including ramified, independent of choices. -/
structure Factors where
  finite : FinitePrime K → ℂ → ℂ
  euler {v} (w : Prolong v) (σ) (h : arithmetic w σ) :
    ∃ (W : Submodule ℂ V) (F : Module.End ℂ W),
      (∀ x, x ∈ W ↔ ∀ g, inertia w g → ρ g x = x) ∧
      (∀ x : W, (F x : V) = ρ σ x) ∧
      (∀ s, finite v s = (LinearMap.det (1 - ((q v : ℂ) ^ (-s)) • F))⁻¹)
  plus : InfinitePlace K → ℕ
  minus : InfinitePlace K → ℕ
  real {v} (h : InfinitePlace.IsReal v) (σ) (hc : conjugation v σ) :
    plus v = Module.finrank ℂ (1 - ρ σ).ker ∧
    minus v = Module.finrank ℂ (1 + ρ σ).ker
  complex {v} (h : ¬ InfinitePlace.IsReal v) :
    plus v = Module.finrank ℂ V ∧ minus v = Module.finrank ℂ V

variable {ρ}

def L (D : Factors ρ) (s : ℂ) := ∏' v, D.finite v s

def Gamma (D : Factors ρ) (s : ℂ) :=
  Complex.Gammaℝ s ^ (∑ v, D.plus v) * Complex.Gammaℝ (s+1) ^ (∑ v, D.minus v)

def IsXi (D : Factors ρ) (c : ℝ) (ξ : ℂ → ℂ) : Prop :=
  Differentiable ℂ ξ ∧ ∀ s : ℂ, 1 < s.re →
    ξ s = (s * (s-1)) ^ a ρ * Complex.exp (s * c / 2) * Gamma D s * L D s

end

/-- Artin holomorphy and the Riemann hypothesis -/
def Holomorphy : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
  (∀ v : FinitePrime K, Nonempty (Prolong v) ∧ ∀ w : Prolong v, ∃ σ, arithmetic w σ) ∧
  (∀ v : InfinitePlace K, v.IsReal → ∃ σ, conjugation v σ) ∧
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (G K) V), OpenKernel ρ →
  Nonempty (Factors ρ) ∧ ∀ D : Factors ρ,
    (∀ s : ℂ, 1 < s.re →
      HasProd (fun v => D.finite v s) (L D s) ∧ L D s ≠ 0) ∧
    (∀ c, ∃ ξ, IsXi D c ξ ∧ ξ 0 ≠ 0 ∧ ξ 1 ≠ 0 ∧
      ∀ s : ℂ, ξ s = 0 → s.re = 1/2) ∧
    (a ρ = 0 → ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ s : ℂ, 1 < s.re → f s = L D s)

section
variable [IsGalois ℚ K] (ρ : Representation ℂ Gal(K/ℚ) V)

def inflate (j : K →ₐ[ℚ] AlgebraicClosure ℚ) : Representation ℂ (G ℚ) V :=
  letI := j.toRingHom.toAlgebra
  ρ.comp (AlgEquiv.restrictNormalHom K)

/-- Zero multiplicity. Correctness and independence of choices
are asserted in `OrderSpec`. -/
def order (s : ℂ) : ℕ :=
  Classical.epsilon fun m =>
    ∀ j (D : Factors (inflate ρ j)) c ξ, IsXi D c ξ →
      analyticOrderAt ξ s = m

def kernel (h : Gal(K/ℚ) → ℝ → ℝ) (s : ℂ) (g : Gal(K/ℚ)) (x : ℝ) :=
  Complex.exp ((s - 1/2) * x) * h g x

/-- Any matrix entry of the Fourier matrix (more generally, any coefficient). -/
def F (ℓ : Module.Dual ℂ (Module.End ℂ V)) (h : Gal(K/ℚ) → ℝ → ℝ) (s : ℂ) :=
  (∑' g, (∫ x, kernel h s g x) * ℓ (ρ (g⁻¹))) / Nat.card Gal(K/ℚ)

end

def OrderSpec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
  Nonempty (K →ₐ[ℚ] AlgebraicClosure ℚ) ∧
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(K/ℚ) V) j,
    OpenKernel (inflate ρ j) ∧
    ∀ (D : Factors (inflate ρ j)) c ξ, IsXi D c ξ →
      ∀ s, analyticOrderAt ξ s = order ρ s

/-- Positive interpolation on a half-line -/
def Interpolation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (I : Set ℝ), (∃ T, I = Set.Ici T ∨ I = Set.Iic T) →
  ∀ B : ℝ, 0 < B →
  ∀ h : Gal(K/ℚ) → ℝ → ℝ,
    (∀ g, ContDiff ℝ ∞ (h g)) →
    ((∀ g, HasCompactSupport (h g)) ∨
      (∃ a : ℝ, 0 < a ∧ ∀ j : ℕ, ∃ C : ℝ, ∀ g x,
        |iteratedDeriv j (h g) x| ≤ C * Real.exp (-a * |x|))) →
  ∃ P : Gal(K/ℚ) → ℝ → ℝ,
    (∀ g x, 0 ≤ P g x) ∧ (∀ g, ContDiff ℝ ∞ (P g)) ∧
    (∀ g, tsupport (P g) ⊆ I) ∧
    (∀ j : ℕ, ∃ C : ℝ, ∀ g x,
      |iteratedDeriv j (P g) x| ≤ C * Real.exp (-B * |x|)) ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ Gal(K/ℚ) V), ρ.IsIrreducible →
      ∀ s, 0 < order ρ s →
        (∀ᶠ z in nhds s, ∀ g, Integrable (kernel P z g) ∧ Integrable (kernel h z g)) ∧
        ∀ ℓ, AnalyticAt ℂ (F ρ ℓ P) s ∧ AnalyticAt ℂ (F ρ ℓ h) s ∧
          ∀ k < order ρ s, iteratedDeriv k (F ρ ℓ P) s = iteratedDeriv k (F ρ ℓ h) s

def Statement := Holomorphy ∧ OrderSpec ∧ Interpolation

end BSDSpec.Artin

end OAI.NumberTheory.BirchSwinnertonDyer
