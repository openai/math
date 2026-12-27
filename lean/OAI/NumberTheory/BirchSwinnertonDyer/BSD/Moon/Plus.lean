module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Absolute integral closure and its localizations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

variable (R K : Type) [CommRing R] [Field K] [Algebra R K]

/-- Absolute integral closure, inside the algebraic closure of the
generic field. -/
abbrev Plus := (integralClosure R (AlgebraicClosure K) : Type)

namespace Plus
variable {R K}

variable (R)

/-- Action via a Galois element. -/
def act (σ : Gal(AlgebraicClosure K/K)) : Plus R K →+* Plus R K :=
  ((σ.toRingEquiv.toRingHom).comp (algebraMap _ _)).codRestrict _ fun x =>
    IsIntegral.map σ x.property

@[simp] theorem act_val (σ) (x : Plus R K) : (act R σ x).val = σ x.val := rfl

@[simp] theorem act_one : act R (K := K) 1 = .id _ := by ext; rfl

theorem act_mul (σ τ : Gal(AlgebraicClosure K/K)) : act R (σ * τ) = (act R σ).comp (act R τ) := by
  ext; rfl

@[simp] theorem val_algebraMap (r : R) :
    (algebraMap R (Plus R K) r).val = algebraMap K _ (algebraMap R K r) := rfl

@[simp] theorem act_algebraMap (σ : Gal(AlgebraicClosure K/K)) (r : R) :
    act R σ (algebraMap R _ r) = algebraMap R _ r := Subtype.ext (σ.commutes _)

theorem act_over (σ : Gal(AlgebraicClosure K/K)) :
    (act R σ).comp (algebraMap R _) = algebraMap R _ :=
  RingHom.ext (act_algebraMap R σ)

variable (K) [IsFractionRing R K]

theorem ac_injective : Function.Injective (algebraMap R (AlgebraicClosure K)) :=
  (algebraMap K (AlgebraicClosure K)).injective.comp (IsFractionRing.injective R K)

theorem injective : Function.Injective (algebraMap R (Plus R K)) :=
  fun _ _ e => ac_injective R K (congrArg Subtype.val e)

include K in
theorem domain : IsDomain R :=
  (IsFractionRing.injective R K).isDomain _

theorem fraction : IsFractionRing (Plus R K) (AlgebraicClosure K) := by
  have := domain R K
  have : Algebra.IsAlgebraic R (AlgebraicClosure K) :=
    ⟨fun x => (IsFractionRing.isAlgebraic_iff R K _).mpr (Algebra.IsAlgebraic.isAlgebraic x)⟩
  exact IsIntegralClosure.isFractionRing_of_algebraic R _ (fun _ e =>
    ac_injective R K (e.trans (map_zero _).symm))

theorem closed : IsIntegrallyClosed (Plus R K) := by
  have := fraction R K
  exact (isIntegrallyClosed_iff (AlgebraicClosure K)).mpr fun {x} hx =>
    ⟨⟨x, isIntegral_trans x hx⟩, rfl⟩

end Plus

section
variable {B L : Type} [CommRing B] [Field L] (u : B →+* L)

def hubIdeal := RingHom.ker u

instance : (hubIdeal u).IsPrime := RingHom.ker_isPrime u

/-- Localization at a geometric (or field-valued) point. -/
abbrev Hub := Localization.AtPrime (hubIdeal u)

namespace Hub

abbrev i := algebraMap B (Hub u)

theorem isUnit (b) : IsUnit (i u b) ↔ u b ≠ 0 :=
  IsLocalization.AtPrime.isUnit_to_map_iff _ (hubIdeal u) b

variable {S : Type} [CommRing S]

theorem lift (v : B →+* S) (h : ∀ b, u b ≠ 0 → IsUnit (v b)) :
    ∃ j : Hub u →+* S, j.comp (i u) = v :=
  ⟨_, IsLocalization.lift_comp (fun b : (hubIdeal u).primeCompl => h b b.property)⟩

theorem ext {j k : Hub u →+* S} (e : j.comp (i u) = k.comp (i u)) : j = k :=
  IsLocalization.ringHom_ext (hubIdeal u).primeCompl e

/-- Residue map of the localization. -/
def out : Hub u →+* L := (lift u u fun _ => isUnit_iff_ne_zero.mpr).choose

theorem out_i : (out u).comp (i u) = u :=
  (lift u u fun _ => isUnit_iff_ne_zero.mpr).choose_spec

instance : IsLocalHom (out u) where
  map_nonunit x hu := by
    obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj (hubIdeal u).primeCompl x
    change x * i u b = i u a at e
    have : IsUnit (out u (i u a)) := by
      rw [← e, map_mul]
      exact hu.mul (((isUnit u _).mpr b.property).map _)
    rw [← RingHom.comp_apply, out_i] at this
    have ha := (isUnit u a).mpr this.ne_zero
    rw [← e] at ha
    exact isUnit_of_mul_isUnit_left ha

theorem closed [IsDomain B] [IsIntegrallyClosed B] : IsIntegrallyClosed (Hub u) :=
  isIntegrallyClosed_of_isLocalization _ _
    (hubIdeal u).primeCompl_le_nonZeroDivisors

theorem fraction [IsDomain B] [Algebra B K] [IsFractionRing B K]
    (j : Hub u →+* K) (e : j.comp (i u) = algebraMap B K) :
    letI := j.toAlgebra
    IsFractionRing (Hub u) K := by
  let := j.toAlgebra
  have : IsScalarTower B (Hub u) K := .of_algebraMap_eq' e.symm
  exact .isFractionRing_of_isDomain_of_isLocalization (hubIdeal u).primeCompl _ _

end Hub
end

namespace Plus

variable {R K} {L : Type} [Field L] (u : Plus R K →+* L)

theorem exists_gen :
    ∃ j : Hub u →+* AlgebraicClosure K, j.comp (Hub.i u) = algebraMap _ _ :=
  Hub.lift _ _ fun _ hb => isUnit_iff_ne_zero.mpr fun e =>
    hb ((congrArg u (Subtype.ext e)).trans (map_zero _))

/-- Generic map of a localization of R⁺. -/
def gen := (exists_gen u).choose

theorem gen_i : (gen u).comp (Hub.i u) = algebraMap _ _ :=
  (exists_gen u).choose_spec

theorem gen_fraction [IsFractionRing R K] :
    letI := (gen u).toAlgebra
    IsFractionRing (Hub u) (AlgebraicClosure K) :=
  letI := fraction R K
  Hub.fraction _ u _ (gen_i u)

open Polynomial in
private theorem splits_of_closed {S : Type} [CommRing S] [IsIntegrallyClosed S]
    (L : Type) [Field L] [IsAlgClosed L] [Algebra S L] [IsFractionRing S L]
    (p : Polynomial S) (h : p.Monic) : p.Splits :=
  .of_splits_map_of_injective (IsFractionRing.injective S L) (IsAlgClosed.splits _) fun _ ha =>
    (isIntegrallyClosed_iff L).mp ‹_› ⟨p, h, by
      rw [← eval_map]
      exact (mem_roots (h.map _).ne_zero).mp ha⟩

theorem hub_closed [IsFractionRing R K] : IsIntegrallyClosed (Hub u) :=
  letI := closed R K
  Hub.closed u

theorem hub_splits [IsFractionRing R K] (p : Polynomial (Hub u)) (h : p.Monic) : p.Splits :=
  letI := hub_closed u
  letI := (gen u).toAlgebra
  letI := gen_fraction u
  splits_of_closed (AlgebraicClosure K) p h

end Plus
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
