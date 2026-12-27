module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-!
# Discriminant and ramification

Bridge between arithmetic unramifiedness phrased using finite places
and divisibility of the integer discriminant. Also a discriminant bound in the Galois case.
For `d = degree` and `m` divisible by all primes dividing the discriminant, the different
divides (`d m`): indeed if `g` is their gcd, write the ideals as `g R`, `g Q` respectively;
then traces on `Q` are divisible by `d m` from the definition of the different. Suitably
exploiting `d = trace(1)` and Galois symmetry, we find each prime over `m` contains `Q`;
the quotient `R` has no prime divisors.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open NumberField

variable {K : Type} [Field K] [NumberField K] [Places K]

private lemma not_dvd_discr_aux (v : FPlace K) (h : ¬ (v.p : ℤ) ∣ discr K) :
    v.asIdeal.ramificationIdx ℤ = 1 := by
  rw [Ideal.ramificationIdx_eq_one_iff]
  refine (not_dvd_discr_iff_forall_mem K (𝓞 K)
    (Nat.prime_iff_prime_int.mp v.p.prop)).mp h _ (by infer_instance) ?_
  rw [Int.cast_natCast]
  exact v.p_mem

lemma FPlace.ramificationIdx_int (v : FPlace K) :
    v.asIdeal.ramificationIdx ℤ = v.ramificationIdx ℚ := by
  rw [Ideal.ramificationIdx_tower (v.below ℚ).asIdeal, not_dvd_discr_aux, one_mul]
  rw [discr_rat]
  exact_mod_cast (v.below ℚ).p.prop.not_dvd_one

lemma FPlace.ramificationIdx_eq_one_of_not_dvd_discr (v : FPlace K)
    (h : ¬ (v.p : ℤ) ∣ discr K) :
    v.ramificationIdx ℚ = 1 :=
  v.ramificationIdx_int ▸ not_dvd_discr_aux v h

variable (K) in
lemma not_dvd_discr_iff_ramificationIdx (p : Nat.Primes) :
    ¬ (p : ℤ) ∣ discr K ↔ ∀ v : FPlace K, v.p = p → v.ramificationIdx ℚ = 1 := by
  constructor
  · rintro h v rfl
    exact v.ramificationIdx_eq_one_of_not_dvd_discr h
  · intro h
    refine (not_dvd_discr_iff_forall_mem K (𝓞 K)
      (Nat.prime_iff_prime_int.mp p.prop)).mpr ?_
    intro P hP hp
    rw [Int.cast_natCast] at hp
    have hne : P ≠ ⊥ := by
      rintro rfl
      exact (Nat.cast_ne_zero.mpr p.prop.ne_zero) (show ((p : ℕ) : 𝓞 K) = 0 from hp)
    obtain ⟨v, hv⟩ := (FPlace.equivPrime (K := K)).surjective ⟨P, hP, hne⟩
    have : v.asIdeal = P := congrArg _ hv
    subst P
    rw [← Ideal.ramificationIdx_eq_one_iff, FPlace.ramificationIdx_int]
    exact h v (Subtype.ext ((Nat.prime_dvd_prime_iff_eq v.p.prop p.prop).mp
      ((v.natCast_mem _).mp hp)))

variable [IsGalois ℚ K]

open scoped Pointwise

omit [Places K] in
/-- If traces of an ideal lie in (`degree * m`), every prime over `m` contains it. -/
private lemma le_of_trace (I P : Ideal (𝓞 K)) [P.IsPrime] (m : ℤ)
    (hm : (m : 𝓞 K) ∈ P)
    (ht : ∀ x ∈ I, ↑(Module.finrank ℚ K) * m ∣ Algebra.trace ℤ _ x) :
    I ≤ P := by
  let d : ℤ := Module.finrank ℚ K
  let J : Ideal (𝓞 K) :=
    { carrier := {x | ∀ y, d * m ∣ Algebra.trace ℤ _ (y * x)}
      zero_mem' := fun y => by simp
      add_mem' := fun {x z} hx hz y => by
        rw [mul_add, map_add]
        exact dvd_add (hx _) (hz _)
      smul_mem' := fun z x hx y => by
        rw [smul_eq_mul, ← mul_assoc]
        exact hx _ }
  have le : J.under ℤ ≤ P.under ℤ := by
    intro x hx
    have h := (show algebraMap ℤ (𝓞 K) x ∈ J from hx) 1
    rw [one_mul, Algebra.trace_algebraMap, RingOfIntegers.rank, nsmul_eq_mul] at h
    have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    rw [mul_dvd_mul_iff_left hd] at h
    obtain ⟨z, rfl⟩ := h
    rw [Ideal.mem_under, map_mul, algebraMap_int_eq]
    exact Ideal.mul_mem_right _ _ hm
  obtain ⟨Q, leQ, _, hQ⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (P.under ℤ) J le
  have : Q.LiesOver (P.under ℤ) := ⟨hQ.symm⟩
  obtain ⟨σ, hσ⟩ :=
    Ideal.exists_smul_eq_of_isGaloisGroup (P.under ℤ) P Q Gal(K/ℚ)
  intro x hx
  rw [← Ideal.smul_mem_pointwise_smul_iff (a := σ), hσ]
  apply leQ
  let e := MulSemiringAction.toAlgEquiv ℤ (𝓞 K) σ
  intro y
  obtain ⟨z, rfl⟩ := e.surjective y
  change d * m ∣ Algebra.trace ℤ _ (e z * e x)
  rw [← map_mul, Algebra.trace_eq_of_algEquiv]
  exact ht _ (Ideal.mul_mem_left _ _ hx)

omit [Places K] in
private lemma different_dvd (m : ℤ)
    (hm : ∀ P : Ideal (𝓞 K), P.IsMaximal → differentIdeal ℤ (𝓞 K) ≤ P →
      (m : 𝓞 K) ∈ P) :
    differentIdeal ℤ (𝓞 K) ∣ Ideal.map (algebraMap ℤ (𝓞 K))
      (Ideal.span {↑(Module.finrank ℚ K) * m}) := by
  let D := differentIdeal ℤ (𝓞 K)
  let I := Ideal.map (algebraMap ℤ (𝓞 K))
    (Ideal.span {↑(Module.finrank ℚ K) * m})
  let g := D ⊔ I
  have hg : g ≠ 0 := by
    intro h
    exact differentIdeal_ne_bot (le_bot_iff.mp ((show D ≤ g from le_sup_left).trans h.le))
  have hd : g ∣ D := Ideal.dvd_iff_le.mpr le_sup_left
  obtain ⟨Q, hQ⟩ : g ∣ I := Ideal.dvd_iff_le.mpr le_sup_right
  obtain ⟨R, hR⟩ := hd
  have hsup : R ⊔ Q = 1 := by
    apply mul_left_cancel₀ hg
    rw [Ideal.mul_sup, ← hR, ← hQ, mul_one]
  suffices R = 1 by
    change D ∣ I
    rw [hR, this, mul_one]
    exact ⟨Q, hQ⟩
  by_contra hne
  obtain ⟨P, hP, hp⟩ := Ideal.exists_le_maximal R (by simpa using hne)
  have hPD : D ≤ P := hR.trans_le (_root_.Ideal.mul_le_right.trans hp)
  have hPQ : Q ≤ P := by
    apply le_of_trace Q P m (hm P hP hPD)
    intro x hx
    rw [← Algebra.intTrace_eq_trace, ← Ideal.mem_span_singleton]
    by_contra he
    exact not_dvd_differentIdeal_of_intTrace_not_mem ℤ g Q hQ.symm x hx he ⟨R, hR⟩
  have : (⊤ : Ideal (𝓞 K)) ≤ P := by simpa [hsup] using sup_le hp hPQ
  exact hP.ne_top (top_le_iff.mp this)

variable (K) in
omit [Places K] in
/-- An upper bound for the discriminant in the Galois case. The proof uses
Galois symmetry to exploit the trace of 1, avoiding a local different calculation. -/
lemma natAbs_discr_dvd_pow (m : ℕ)
    (hm : ∀ p : Nat.Primes, (p : ℤ) ∣ discr K → (p : ℕ) ∣ m) :
    (discr K).natAbs ∣ (Module.finrank ℚ K * m) ^ Module.finrank ℚ K := by
  have hpm (P : Ideal (𝓞 K)) (hmax : P.IsMaximal) (hp : differentIdeal ℤ (𝓞 K) ≤ P) :
      ((m : ℤ) : 𝓞 K) ∈ P := by
    have hn : (discr K).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero K)
    have h := hp (Ideal.absNorm_mem _)
    rw [absNorm_differentIdeal K, ← Nat.prod_factorization_pow_eq_self hn,
      Finsupp.prod, Nat.cast_prod, Ideal.IsPrime.prod_mem_iff] at h
    obtain ⟨p, hp, h⟩ := h
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    have hdiv : p ∣ m :=
      hm ⟨p, hp.1⟩ (by rw [← Int.dvd_natAbs]; exact_mod_cast hp.2.1)
    rw [Nat.cast_pow] at h
    obtain ⟨z, rfl⟩ := hdiv
    rw [Int.cast_natCast, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (hmax.isPrime.mem_of_pow_mem _ h)
  have h := map_dvd Ideal.absNorm (different_dvd (m : ℤ) hpm)
  rwa [absNorm_differentIdeal K, Ideal.map_span, Set.image_singleton,
    Ideal.absNorm_span_singleton, Algebra.norm_algebraMap, RingOfIntegers.rank,
    ← Nat.cast_mul, ← Nat.cast_pow, Int.natAbs_natCast] at h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
