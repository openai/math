module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Flat.TorsionFree

/-! # Divisibility of a fiber degree -/

open Polynomial

namespace OAI.AlgebraicGeometry.Langlands.PencilDegree

section

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  [IsDomain R] [IsDedekindDomain S]
  [Module.Finite R S] [Module.Flat R S]

open UniqueFactorizationMonoid

lemma full (p : Ideal R) [p.IsPrime] (hp : p.map (algebraMap R S) ≠ 0)
    (I : Ideal S) (n : ℕ) (e : p.map (algebraMap R S) = I ^ n) :
    n ∣ Module.finrank R S := by
  classical
  have : Finite (p.primesOver S) :=
    (PrimeSpectrum.primesOverOrderIsoFiber R S p).finite_iff.mpr inferInstance
  let := Fintype.ofFinite (p.primesOver S)
  rw [← p.sum_ramification_inertia_eq_finrank]
  apply Finset.dvd_sum
  intro q _
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p _ hp, e,
    normalizedFactors_pow, Multiset.count_nsmul, mul_assoc]
  exact dvd_mul_right ..

lemma special (p : Ideal R) [p.IsPrime] (hp : p.map (algebraMap R S) ≠ 0)
    (x : Ideal S) [x.IsPrime] [x.LiesOver p] (hx : x ≠ 0) (ho : x.inertiaDeg R = 1)
    (I : Ideal S) (a n : ℕ) (e : p.map (algebraMap R S) = x ^ a * I ^ n) :
    ∃ b, Module.finrank R S = a + n * b := by
  classical
  have : Finite (p.primesOver S) :=
    (PrimeSpectrum.primesOverOrderIsoFiber R S p).finite_iff.mpr inferInstance
  let := Fintype.ofFinite (p.primesOver S)
  have hfx : normalizedFactors x = {x} := by
    rw [normalizedFactors_irreducible (Ideal.prime_of_isPrime hx inferInstance).irreducible]
    simp
  have hq (q : p.primesOver S) :
      q.1.ramificationIdx R =
        (if q.1 = x then a else 0) + n * (normalizedFactors I).count q.1 := by
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p _ hp,e]
    obtain ⟨l,r⟩ := mul_ne_zero_iff.mp (e ▸ hp)
    rw [normalizedFactors_mul l r, normalizedFactors_pow,normalizedFactors_pow,hfx]
    simp [Multiset.count_nsmul, Multiset.count_singleton]

  let qx : p.primesOver S := ⟨x, inferInstance, inferInstance⟩
  rw [← p.sum_ramification_inertia_eq_finrank]
  simp_rw [hq, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine ⟨_, congrArg (· + _) ?_⟩
  rw [Fintype.sum_eq_single qx]
  · simp [qx,ho]
  · intro q h
    rw [ite_eq_right (fun e => h (Subtype.ext e)), zero_mul]

end

open scoped Polynomial

lemma fibers {R S : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    [Algebra R S] [Module.Finite R S] {K : Type} [Field K] (x : S →+* K)
    (hs : Function.Surjective (x ∘ algebraMap R S))
    (p q : Ideal R) [p.IsMaximal] [q.IsPrime] (hq : q ≠ ⊥)
    (hp : p.map (algebraMap R S) ≠ 0)
    {a n : ℕ} (ha : a ≠ 0) (I J : Ideal S)
    (e : p.map (algebraMap R S) = RingHom.ker x ^ a * I ^ n)
    (f : q.map (algebraMap R S) = J ^ n) :
    n ∣ a := by
  let r := RingHom.ker x
  have : r.IsMaximal := RingHom.ker_isMaximal_of_surjective x hs.of_comp
  have hle : p.map (algebraMap R S) ≤ r :=
    e.le.trans (Ideal.mul_le_left.trans (Ideal.pow_le_self ha))
  have hr : p = r.comap (algebraMap R S) :=
    Ideal.IsMaximal.eq_of_le inferInstance Ideal.IsPrime.ne_top'
      (Ideal.map_le_iff_le_comap.mp hle)
  have : r.LiesOver p := ⟨hr⟩
  have hi : Function.Injective (algebraMap R S) := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hk
    have : RingHom.ker (algebraMap R S) = p :=
      (Ring.DimensionLEOne.maximalOfPrime hk (RingHom.ker_isPrime _)).eq_of_le Ideal.IsPrime.ne_top'
        ((Ideal.comap_mono bot_le).trans hr.ge)
    exact hp ((Ideal.map_eq_bot_iff_le_ker _).mpr this.ge)
  have ho : r.inertiaDeg R = 1 := by
    let := Ideal.Quotient.field p
    rw [Ideal.inertiaDeg_eq_of_isMaximal p r, finrank_eq_one_iff_of_nonzero' 1 one_ne_zero]
    rintro w
    obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨t,ht⟩ := hs (x s)
    refine ⟨Ideal.Quotient.mk p t, ?_⟩
    rw [Algebra.smul_def, mul_one]
    exact Ideal.Quotient.eq.mpr (show x (algebraMap R S t - s) = 0 by rw [map_sub]; exact sub_eq_zero.mpr ht)
  have : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  have : Ring.DimensionLEOne S := Ring.DimensionLEOne.of_isIntegral R S
  have : IsNoetherianRing S := IsNoetherianRing.of_finite R S
  have : IsDedekindDomain S := {}
  obtain ⟨b,hb⟩ := special p hp r (ne_bot_of_le_ne_bot hp hle) ho I a n e
  have := full q (by rwa [Ideal.zero_eq_bot, Ne, Ideal.map_eq_bot_iff_of_injective hi]) J n f
  rwa [hb, ← Nat.dvd_add_iff_left (dvd_mul_right ..)] at this

/-- A finite cover of the affine line by a normal integral affine curve.
Suppose the fibers over zero and one are multiples of n except for an
extra multiplicity a at one rational point over zero. Then n divides a. -/
public theorem dvd {K : Type} [Field K] {A : Type} [CommRing A]
    [IsDomain A] [IsIntegrallyClosed A]
    (φ : K[X] →+* A) (x : A →+* K) (hf : φ.Finite)
    (hs : Function.Surjective (x ∘ φ)) (hn : Ideal.span {φ X} ≠ ⊥)
    {a n : ℕ} (I J : Ideal A)
    (e : Ideal.span {φ X} = RingHom.ker x ^ a * I ^ n)
    (f : Ideal.span {φ X - 1} = J ^ n) :
    n ∣ a := by
  by_cases ha : a = 0
  · simp [ha]
  let := φ.toAlgebra
  have : Module.Finite K[X] A := hf
  have : (Ideal.span {(X : K[X])}).IsMaximal := Ring.DimensionLEOne.maximalOfPrime
    (by simp) ((Ideal.span_singleton_prime X_ne_zero).mpr prime_X)
  have : (Ideal.span {X - C (1 : K)}).IsPrime :=
    (Ideal.span_singleton_prime (X_sub_C_ne_zero _)).mpr (prime_X_sub_C _)
  apply fibers x (R := K[X]) hs (Ideal.span {X}) (Ideal.span {X - C 1}) _ _ ha I J
  · rw [Ideal.map_span, Set.image_singleton]; exact e
  · rw [Ideal.map_span, Set.image_singleton,map_sub,map_one,map_one]; exact f
  · exact mt Ideal.span_singleton_eq_bot.mp (X_sub_C_ne_zero _)
  · rw [Ideal.map_span, Set.image_singleton]; exact hn

end OAI.AlgebraicGeometry.Langlands.PencilDegree
