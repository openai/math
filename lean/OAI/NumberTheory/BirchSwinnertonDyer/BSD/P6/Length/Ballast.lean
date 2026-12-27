module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Key
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Vertical
public import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Height one in the weight ring
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Length

open Common Patch Brand Function IsLocalRing PowerSeries
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open LinearMap (lsmul ker)
open Module (length)


section
variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (v : Ideal A) [v.IsPrime] (hh : v.height = 1)
include hh

omit [IsNoetherianRing A] in
theorem prime_slot {a : A} (ha : Prime a) (h : a ∈ v) : v = Ideal.span {a} :=
  Ideal.eq_span_singleton_of_height_eq_one hh h ha

theorem dvr_slot [UniqueFactorizationMonoid A] :
    IsDiscreteValuationRing (Localization v.primeCompl) := by
  let B := Localization.AtPrime v
  have hv : v ≠ ⊥ := fun h => by rw [h,Ideal.height_bot] at hh; simp at hh
  obtain ⟨x,hx,hp⟩ := UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime.mp
    inferInstance v hv inferInstance
  have nf : ¬ IsField B := fun k => by
    have hx0 : algebraMap A B x ≠ 0 :=
      (map_ne_zero_iff _ (IsLocalization.injective B v.primeCompl_le_nonZeroDivisors)).mpr hp.ne_zero
    exact (IsLocalization.AtPrime.isUnit_to_map_iff B v x).mp (isUnit_iff_exists_inv.mpr (k.mul_inv_cancel hx0)) hx
  refine ((IsDiscreteValuationRing.TFAE B nf).out 5 1).mp ?_
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal v]
  let f := algebraMap A B
  change (v.map f).IsPrincipal
  rw [congrArg (Ideal.map f) (prime_slot v hh hp hx),Ideal.map_span,Set.image_singleton]
  infer_instance

end

variable (p : Primes)
local notation "R" => Λ p

theorem x_mem : (X : R) ∈ maximalIdeal R := by
  change ¬ IsUnit _
  simp [isUnit_iff_constantCoeff]

theorem max_slot (a : R) :
    a ∈ maximalIdeal R ↔ ∃ b : R, (p.val : R) ∣ a - X*b := by
  change ¬ IsUnit _ ↔ _
  rw [isUnit_iff_constantCoeff]
  change constantCoeff a ∈ maximalIdeal _ ↔ _
  rw [PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  constructor
  · intro h
    refine ⟨mk (fun i => coeff (i+1) a),?_⟩
    rw [← sub_const_eq_X_mul_shift a,sub_sub_cancel,← map_natCast
      (C («R»:=ℤ_[p.val]))]
    exact map_dvd _ h
  · rintro ⟨_,h⟩
    simpa using map_dvd constantCoeff h

theorem max_le {I : Ideal R} (hp : (p.val : R) ∈ I) (hx : (X : R) ∈ I) :
    maximalIdeal R ≤ I := by
  intro a ha
  obtain ⟨b,c,e⟩ := (max_slot p a).mp ha
  rw [sub_eq_iff_eq_add.mp e]
  exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_right _ hx)


variable (v : Ideal (Λ p)) [v.IsPrime] (hh : v.height = 1)

include hh in
theorem vertical_slot (hv : (p.val : R) ∈ v) : v = Ideal.span {(p.val : R)} :=
  prime_slot v hh (vertical_prime p) hv

theorem p_dvd {a : ℤ_[p]} (ha : a ≠ 0) :
    ∃ n : ℕ, C a ∣ (p.val : R)^n := by
  refine ⟨a.valuation, ?_⟩
  conv_lhs => rw [PadicInt.unitCoeff_spec ha]
  rw [ map_mul, map_pow, map_natCast]
  exact ((PadicInt.unitCoeff ha).isUnit.map C).dvd_mul_left.mp dvd_rfl

theorem horizontal_half (hv : (p.val : R) ∉ v) {a : ℤ_[p]} (ha : a ≠ 0) :
    C a ∈ v.primeCompl := by
  intro he
  obtain ⟨n,x,h⟩ := p_dvd p ha
  exact v.primeCompl.pow_mem hv n (h.symm ▸ v.mul_mem_right x he)

include hh in
theorem vertical_x (hv : (p.val : R) ∈ v) : (X : R) ∈ v.primeCompl := by
  change X ∉ v
  rw [vertical_slot p v hh hv]
  rw [Ideal.mem_span_singleton, ← vertical_zero,vertical_X]
  exact X_ne_zero

end BSD.P6.Length

namespace BSD.P6.Length

open Function IsDiscreteValuationRing

variable {A : Type} [CommRing A] [IsDomain A]

theorem slot_inj (v : Ideal A) [v.IsPrime] :
    Injective (algebraMap A (Localization v.primeCompl)) :=
  IsLocalization.injective _ v.primeCompl_le_nonZeroDivisors

variable [IsNoetherianRing A]

theorem slot_span {p : A} (hp : Prime p) :
    (Ideal.span {p}).height = 1 :=
  Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hp.ne_zero) hp.not_isUnit

variable [UniqueFactorizationMonoid A]

theorem slot_free (v : Ideal A) [v.IsPrime] (hv : v.height = 1) (x : A) :
    toll v.primeCompl x = 0 ↔ x ∉ v := by
  have := dvr_slot v hv
  rw [toll_eq, addVal_eq_zero_iff]
  exact IsLocalization.AtPrime.isUnit_to_map_iff _ v x

theorem dvd_of_toll (hp : ∃ p : A, Prime p) (x y : A)
    (h : ∀ (v : Ideal A) [v.IsPrime], v.height = 1 →
      toll v.primeCompl x ≤ toll v.primeCompl y) :
    x ∣ y := by
  induction x using UniqueFactorizationMonoid.induction_on_prime generalizing y with
  | h₁ =>
    obtain ⟨p, pp⟩ := hp
    let v := Ideal.span {p}
    have : v.IsPrime := (Ideal.span_singleton_prime pp.ne_zero).mpr pp
    have := dvr_slot v (slot_span pp)
    rw [zero_dvd_iff]
    by_contra hy
    exact (toll_short _ (slot_inj v)).mp ((h v (slot_span pp)).trans_lt
      (lt_top_iff_ne_top.mpr ((toll_short _ (slot_inj v)).mpr hy))).ne rfl
  | h₂ x u => exact u.dvd
  | _ x p _ pp ih =>
    let v := Ideal.span {p}
    have : v.IsPrime := (Ideal.span_singleton_prime pp.ne_zero).mpr pp
    have hv := slot_span pp
    have mem : y ∈ v := by
      by_contra hy
      have zero := le_zero_iff.mp ((h v hv).trans_eq ((slot_free v hv _).mpr hy))
      exact (slot_free v hv _).mp zero (Ideal.mem_span_singleton.mpr (dvd_mul_right ..))
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp mem
    refine mul_dvd_mul_left p (ih z ?_)
    intro w _ hw
    have := dvr_slot w hw
    have e := h w hw
    rw [toll_mul, toll_mul] at e
    exact (WithTop.add_le_add_iff_left ((toll_short _ (slot_inj w)).mpr pp.ne_zero)).mp e

theorem associated_of_toll (hp : ∃ p : A, Prime p) (x y : A)
    (h : ∀ (v : Ideal A) [v.IsPrime], v.height = 1 →
      toll v.primeCompl x = toll v.primeCompl y) :
    Associated x y :=
  associated_of_dvd_dvd (dvd_of_toll hp x y fun v _ hv => (h v hv).le)
    (dvd_of_toll hp y x fun v _ hv => (h v hv).ge)

end BSD.P6.Length

end OAI.NumberTheory.BirchSwinnertonDyer
