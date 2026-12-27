module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianProjective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic
public import Mathlib.RepresentationTheory.Character
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set


set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8
open Abelian
open scoped TensorProduct

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {T V : Type} [AddCommGroup T] [Module ℂ T] [AddCommGroup V] [Module ℂ V]

/-- Intertwiners into the projected points. -/
def pointMaps (A : Points K) (e : A.Coeff) (τ : Representation ℂ Gal(F/K) T) :
    Submodule ℂ (T →ₗ[ℂ] LinearMap.range (A.action (algebraMap K F) e)) where
  carrier := {f | ∀ g x, (f (τ g x)).val =
    (A.map g.toAlgHom.toRingHom g.toAlgHom.comp_algebraMap).toIntLinearMap.baseChange ℂ (f x).val}
  zero_mem' := fun _ _ => by simp
  add_mem' := fun {f h} hf hh g x => by simp [hf g x, hh g x]
  smul_mem' := fun c {f} hf g x => by simp [hf g x]

def multiplicity (A : Points K) (e : A.Coeff) (τ : Representation ℂ Gal(F/K) T) : ℕ :=
  Module.finrank ℂ (pointMaps A e τ)

/-- Restriction from the absolute Galois group via an embedding. -/
def Restriction (π : Galois K →* Gal(F/K)) : Prop :=
  ∃ i : F →ₐ[K] AlgebraicClosure K, ∀ σ x, σ (i x) = i (π σ x)

variable [NumberField K]

/-- The Euler product on H¹ e tensor τ. -/
def IsArtin (A : Points K) (e : A.Coeff) (τ : Representation ℂ Gal(F/K) T)
    (D : EulerProduct K) : Prop :=
  ∀ π : Galois K →* Gal(F/K), Restriction π →
  ∀ (v : FinitePrime K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ],
    ¬ ℓ.val ∣ q v → ∀ H : H1 A ℓ,
      ∃ p, H.Pullback p ∧
        ∃ r : Representation ℂ (Galois K) (LinearMap.range (p e)),
          Restricted H.ρ r ∧
          IsFactor v (r.tprod (MonoidHom.comp τ π)) (D v)

def MatchesProjection (D : EulerProduct K) (r : ℕ) : Prop :=
  ∃ (Y : Points ℚ) (b : Y.Coeff) (E : EulerProduct ℚ),
    Y.IsAV ∧ IsIdempotentElem b ∧ ProjectionOk Y b ∧ IsProj Y b E ∧
    projRank Y b = r ∧ (∀ s : ℂ, 3/2 < s.re → E.L s = D.L s)

open MeasureTheory in
/-- Phase formula, written in the variable z = s−1. -/
def Phase (D : EulerProduct K) (c : ℂ) : Prop :=
  ∃ f : ℂ → ℂ,
    (∀ z : ℂ, 0 < z.re → AnalyticAt ℂ f z) ∧
    (∀ z : ℂ, 1/2 < z.re → D.L (z+1) = f z) ∧
    IntegrableOn (fun x : ℝ => (logDeriv f x).im) (Set.Ioi 0) ∧
    c / ‖c‖ = Complex.exp (-Complex.I * Complex.ofReal
      (∫ x : ℝ in Set.Ioi 0, (logDeriv f x).im))

structure Solution (A : Points K) (e : A.Coeff) (τ : Representation ℂ Gal(F/K) T) :
    Prop where
  ok : EulerOk A
  restrict : ∃ π : Galois K →* Gal(F/K), Restriction π
  points : FiniteDimensional ℂ (ℂ ⊗[ℤ] A.pts F)
  existsUnique : ∃! D, IsArtin A e τ D
  converges (D) : IsArtin A e τ D → D.Converges
  leading (D) : IsArtin A e τ D → ∃! c, D.HasLeading (multiplicity A e τ) c
  phase (D c) : IsArtin A e τ D → D.HasLeading (multiplicity A e τ) c → Phase D c
  global_log (D) : IsArtin A e τ D →
    ∃ f, MeromorphicOn f Set.univ ∧ Set.EqOn f (logDeriv D.L) {s | 3/2 < s.re}
  reduction (D) : IsArtin A e τ D → MatchesProjection D (multiplicity A e τ)

def Artin : Prop :=
  ∀ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (A : Points K) (e : A.Coeff) {T : Type} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (τ : Representation ℂ Gal(F/K) T),
    A.IsAV → IsIdempotentElem e → Solution A e τ

/-! ## Rational characters -/

def Expansion {G : Type} [Group G] (χ : G → ℂ) (b : Subgroup G → ℚ) : Prop :=
  ∀ g, χ g = ∑ᶠ H, b H * (Nat.card {x : G ⧸ H // g • x = x} : ℂ)

open IntermediateField

variable [NumberField F]

def value (A : Points K) (b : Subgroup Gal(F/K) → ℚ)
    (a : ∀ H : Subgroup Gal(F/K), Arithmetic (A.over (fixedField H))) : ℝ :=
  ∏ᶠ H, (a H).B ^ (b H : ℝ)

/-- Continuation of a quotient as a meromorphic function,
without zeros or poles away from 1 in this domain,
with (possibly negative) order and leading coefficient specified. -/
def LeadingRatio (D E : EulerProduct K) (m : ℤ) (c : ℂ) : Prop :=
  ∃ u : ℂ → ℂ, u 1 = c ∧
    (∀ s, (1 < s.re ∨ s = 1) → AnalyticAt ℂ u s ∧ u s ≠ 0) ∧
    (∀ s : ℂ, 3/2 < s.re → D.L s / E.L s = (s-1)^m * u s)

def Rational : Prop :=
  ∀ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (A : Points K), A.IsAV →
    (∀ H : Subgroup Gal(F/K), (A.over (fixedField H)).IsAV ∧
      Nonempty (Arithmetic (A.over (fixedField H)))) ∧
    ∀ {T V : Type} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
      [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (τ : Representation ℂ Gal(F/K) T) (σ : Representation ℂ Gal(F/K) V),
      let χ := τ.character - σ.character
      (∀ g, ∃ q : ℚ, χ g = q) →
      (∃ b, Expansion χ b) ∧
      ∀ b, Expansion χ b →
      ∀ a, 0 < value A b a ∧
      ∀ D E, IsArtin A 1 τ D → IsArtin A 1 σ E →
        LeadingRatio D E ((multiplicity A 1 τ : ℤ) - multiplicity A 1 σ) (value A b a)

/-! ## Truncated leading terms -/

open Classical in
def truncated (D : EulerProduct K) (S : Finset (FinitePrime K)) : EulerProduct K :=
  fun v => if v ∈ S then 1 else D v

open scoped ComplexConjugate ComplexOrder

/-- Well-defined truncated leading terms, with conjugation and positivity.
See also `Artin` for existence of Euler products. -/
def RealStructure : Prop :=
  ∀ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (A : Points K) (S : Finset (FinitePrime K)), A.IsAV →
    ∀ {T : Type} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
      (τ : Representation ℂ Gal(F/K) T) (D), IsArtin A 1 τ D →
      (truncated D S).Converges ∧
      (∃! c, (truncated D S).HasLeading (multiplicity A 1 τ) c) ∧
      ∀ c, (truncated D S).HasLeading (multiplicity A 1 τ) c →
        c ≠ 0 ∧
        ((∀ g, conj (τ.character g) = τ.character g) → 0 < c) ∧
        ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
          (σ : Representation ℂ Gal(F/K) V) (E), IsArtin A 1 σ E →
          (τ.character = σ.character →
            (truncated E S).HasLeading (multiplicity A 1 σ) c) ∧
          ((∀ g, conj (τ.character g) = σ.character g) →
            (truncated E S).HasLeading (multiplicity A 1 σ) (conj c))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8
