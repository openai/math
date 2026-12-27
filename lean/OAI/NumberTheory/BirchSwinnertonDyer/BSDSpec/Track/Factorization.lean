module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Track.ProfileFacts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ArtinTwists
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Independence


set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Track

open Abelian P5 Set Filter Real MeasureTheory
open scoped Topology

/-- Euler products in scope; d is degree over the ground field. -/
inductive Eligible : {K : Type} → [Field K] → [NumberField K] → EulerProduct K → ℕ → Prop
  | av {K : Type} [Field K] [NumberField K] (A : Points K) (D : EulerProduct K)
      (ha : A.IsAV) (h : IsEuler A D) : Eligible D (2 * A.dim)
  | proj {K : Type} [Field K] [NumberField K] (A : Points K) (e : A.Coeff) (D : EulerProduct K)
      (ha : A.IsAV) (he : IsIdempotentElem e) (h : IsProj A e D)
      (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (G : H1 A ℓ) (p) (hp : G.Pullback p) :
      Eligible D (Module.finrank ℂ (LinearMap.range (p e).dualMap))
  | twist {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
      [Algebra K F] [IsGalois K F]
      (A : Points K) (e : A.Coeff)
      {T : Type} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
      (τ : Representation ℂ Gal(F/K) T) (D : EulerProduct K)
      (ha : A.IsAV) (he : IsIdempotentElem e) (h : P8.IsArtin A e τ D)
      (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (G : H1 A ℓ) (p) (hp : G.Pullback p) :
      Eligible D (Module.finrank ℂ (LinearMap.range (p e)) * Module.finrank ℂ T)
  | tate : Eligible Ports.tateEuler 1
  | circle : Eligible Ports.circleEuler 1
  | truncate {K : Type} [Field K] [NumberField K] {D : EulerProduct K} {d : ℕ}
      (h : Eligible D d) (S) : Eligible (P8.truncated D S) d

/-- Real linear combinations on the initial half-plane (outside, the values
define the vector too but are irrelevant to the conclusion). -/
def space : Submodule ℝ (ℂ → ℝ) :=
  Submodule.span ℝ {f | ∃ (K : Type) (_ : Field K) (_ : NumberField K)
    (D : EulerProduct K) (d : ℕ), Eligible D d ∧ f = logModulus (centered D)}

structure Factorization : Prop where
  -- Choices and convergence.
  choices {K : Type} [Field K] [NumberField K] (A : Points K) : A.IsAV →
    EulerOk A ∧
    (∀ ℓ : Nat.Primes, ∀ [Algebra ℚ_[ℓ] ℂ] (G : H1 A ℓ), ∃! p, G.Pullback p) ∧
    (∀ e, IsIdempotentElem e → ProjectionOk A e)
  twist_exists {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
      [Algebra K F] [IsGalois K F]
      (A : Points K) (e : A.Coeff)
      {T : Type} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
      (τ : Representation ℂ Gal(F/K) T) :
    A.IsAV → IsIdempotentElem e →
      (∃ m : Galois K →* Gal(F/K), P8.Restriction m) ∧ ∃! D, P8.IsArtin A e τ D
  starts {K : Type} [Field K] [NumberField K] {D : EulerProduct K} {d : ℕ} :
    Eligible D d → D.Converges ∧ UnitOn (centered D) initial ∧ logModulus (centered D) ∈ space
  positive {K : Type} [Field K] [NumberField K] (A : Points K) (D : EulerProduct K) :
    A.IsAV → IsEuler A D → RayPositive (centered D)
  -- To identify synthetically over ℚ
  reduce_proj {K : Type} [Field K] [NumberField K] (A : Points K) (e : A.Coeff)
      (D : EulerProduct K) :
    A.IsAV → IsIdempotentElem e → IsProj A e D →
      ∃ (Y : Points ℚ) (b : Y.Coeff) (E : EulerProduct ℚ),
        Y.IsAV ∧ IsIdempotentElem b ∧ IsProj Y b E ∧ EqOn (centered D) (centered E) initial
  -- The results, for all profiles; existence, uniqueness (even in local L¹)
  exists_profile (f) : f ∈ space → ∃ v b, Profile f v b
  identify {f v b} : Profile f v b →
    ∀ g c, Ports.Sparks g c → g =ᵐ[volume.restrict initial] f →
      g =ᵐ[volume] v ∧ c = b ∧
        ∀ z t, Ports.Central g z (c z) t → t = v z
  facts {f v b} : f ∈ space → Profile f v b → Facts v b

structure RightEstimates (h Q : ℂ → ℂ) (n : ℕ) : Prop where
  littlewood : ∃ (C : ℕ) (B : ℝ), 0 < C ∧
    (∀ z : ℂ, 1 / H z.im ≤ z.re →
      ‖Q z‖ + ‖h z‖ ≤ B * M z.im ^ max (1 - 2*z.re) 0 * H z.im ^ C) ∧
    (∀ D : ℝ, (C : ℝ) / 2 < D → ∀ ε : ℝ, 0 < ε →
      ∃ T : ℝ, ∀ z : ℂ, T ≤ |z.im| → D * log (H z.im) / H z.im ≤ z.re →
        exp ‖h z‖ ≤ |z.im| ^ ε)
  degree : ∃ B : ℝ, ∀ z : ℂ, 1/2 ≤ z.re →
    ‖Q z‖ ≤ B * H z.im ∧ exp ‖h z‖ ≤ B * H z.im ^ n

structure RightGrowth : Prop where
  support {f v b} : f ∈ space → Profile f v b → ∀ z ∈ right, b z = 0
  estimate {K : Type} [Field K] [NumberField K] {D : EulerProduct K} {d : ℕ} {v b} :
    Eligible D d → Profile (logModulus (centered D)) v b →
      ∃ h, AnalyticOnNhd ℂ h right ∧ EqOn (fun z => Complex.exp (h z)) (centered D) initial ∧
        EqOn (fun z => (h z).re) v right ∧ EqOn (deriv h) (dLog v b) right ∧
        Tendsto (fun x : ℝ => h x) atTop (𝓝 0) ∧
        RightEstimates h (dLog v b) (d * Module.finrank ℚ K)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Track
