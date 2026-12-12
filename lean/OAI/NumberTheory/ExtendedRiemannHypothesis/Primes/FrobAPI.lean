module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Frob
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import OAI.NumberTheory.Transcendence.Arith.Place.Product
import Mathlib.NumberTheory.RamificationInertia.Galois

/-!
# Frobenius and prime weights: elementary API

* Finite-place weights above a prime and their behavior on
  restriction to a subfield (finset versions).
* Bounds for `mass` and `primeWeight`.
* `mass` on the identity detects completely split primes.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {k K : Type*} [Field k] [NumberField k] [Field K] [NumberField K]

public lemma mem_pPlaces_iff {v : FinPlace K} {p : Nat.Primes} :
    v ∈ pPlaces K p.val ↔ v.resPrime = p :=
  mem_pPlaces.trans Subtype.ext_iff.symm

lemma finsum_pPlaces (p : Nat.Primes) (F : Place K → ℝ)
    (hF : ∀ v, F v ≠ 0 → v.base = some p) :
    ∑ᶠ v, F v = ∑ v ∈ pPlaces K p.val, F (.fin v) := by
  rw [finsum_eq_sum_of_support_subset F (s := (pPlaces K p.val).image Place.fin),
    Finset.sum_image]
  · exact fun _ _ _ _ => Place.fin.inj
  · rintro (v|v) hv
    · cases hF _ hv
    · exact Finset.mem_image.mpr
        ⟨v, mem_pPlaces_iff.mpr (Option.some.inj (hF _ hv)), rfl⟩

variable (K) in
public lemma sum_weight_pPlaces (p : Nat.Primes) :
    ∑ v ∈ pPlaces K p.val, v.place.weight = 1 := by
  rw [← Place.sum_weight_base K (some p), finsum_pPlaces p]
  · refine Finset.sum_congr rfl fun v hv => ?_
    rw [ite_eq_left (by simp [mem_pPlaces_iff.mp hv])]
  · intro v h
    exact of_not_not fun h' => h (ite_eq_right h')

lemma weight_fiber (i : k →+* K) {p : Nat.Primes}
    (u : FinPlace k) (hu : u ∈ pPlaces k p.val) :
    ∑ v ∈ (pPlaces K p.val).filter (fun v => v.comap i = u), v.place.weight =
      u.place.weight := by
  rw [← Place.sum_weight_comap i u.place, finsum_pPlaces p, Finset.sum_filter]
  · simp [Place.comap_fin]
  · intro v h
    split at h
    · rename_i he
      rw [← Place.base_comap i, he]
      simp [mem_pPlaces_iff.mp hu]
    · contradiction

/-- Restricted places, weighted by normalized absolute local degree,
again have that distribution. -/
public lemma weight_push (i : k →+* K) (p : Nat.Primes) (F : FinPlace k → ℂ) :
    ∑ v ∈ pPlaces K p.val, (v.place.weight : ℂ) * F (v.comap i) =
    ∑ u ∈ pPlaces k p.val, (u.place.weight : ℂ) * F u := by
  have hm : ∀ v ∈ pPlaces K p.val, v.comap i ∈ pPlaces k p.val := by simp
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [← weight_fiber i u hu, Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]

public lemma IsFrob.pow_smul_sub_mem {v : FinPlace K} {h : Gal(K/ℚ)}
    (hf : IsFrob v h⁻¹) (x : 𝓞 K) :
    (h • x) ^ v.resPrime.val - x ∈ v.asIdeal := by
  simpa using neg_mem (hf.2 (h • x))

public lemma mass_nonneg (g : Gal(K/ℚ)) (p : Nat.Primes) : 0 ≤ mass g p :=
  Finset.sum_nonneg fun v _ => v.place.weight_pos.le

public lemma mass_le_one (g : Gal(K/ℚ)) (p : Nat.Primes) : mass g p ≤ 1 := by
  rw [← sum_weight_pPlaces K p]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
    fun v _ _ => v.place.weight_pos.le

public lemma dLog_pos (p : Nat.Primes) : 0 < dLog p := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  exact mul_pos (div_pos (sub_pos.mpr hp) (by positivity)) (Real.log_pos hp)

public lemma primeWeight_nonneg (g : Gal(K/ℚ)) (p : Nat.Primes) : 0 ≤ primeWeight g p :=
  mul_nonneg (mass_nonneg ..) (dLog_pos p).le

public lemma primeWeight_le (g : Gal(K/ℚ)) (p : Nat.Primes) :
    primeWeight g p ≤ Real.log p.val / p.val := by
  refine (mul_le_of_le_one_left (dLog_pos p).le (mass_le_one g p)).trans ?_
  unfold dLog
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  field_simp
  nlinarith [Real.log_pos hp]

open Polynomial in
/-- Absolute inertia degree one iff the residue-field Frobenius
is trivial. -/
public lemma pow_fixed_iff (v : FinPlace K) :
    (∀ x : 𝓞 K, x - x ^ v.resPrime.val ∈ v.asIdeal) ↔ v.f = 1 := by
  let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field _
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have hc : Fintype.card (𝓞 K ⧸ v.asIdeal) = v.resPrime.val ^ v.f := by
    rw [← Nat.card_eq_fintype_card]
    exact v.absNorm_eq
  simp only [← Ideal.Quotient.eq, map_pow]
  constructor
  · intro h
    by_contra hf
    have hp := v.resPrime.property.one_lt
    have heq : (X : Polynomial (𝓞 K ⧸ v.asIdeal)) = X ^ v.resPrime.val := by
      refine eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id ?_ ?_
      · intro x
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        simpa using h x
      · rw [hc, natDegree_X, natDegree_X_pow, max_eq_right hp.le]
        simpa using Nat.pow_lt_pow_right hp
          (lt_of_le_of_ne v.f_pos (Ne.symm hf) : 1 < v.f)
    exact hp.ne (by simpa using congrArg natDegree heq)
  · intro h x
    rw [h, pow_one] at hc
    rw [← hc, FiniteField.pow_card]

public lemma isFrob_one_iff (v : FinPlace K) :
    IsFrob v 1 ↔ v.deg = 1 := by
  simp [IsFrob, pow_fixed_iff, FinPlace.deg]

/-- At a completely split prime the integers admit a map to the prime field. -/
public lemma Splits.exists_map {p : Nat.Primes} (h : Splits K p) :
    Nonempty (𝓞 K →+* ZMod p.val) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨v, hv⟩ := pPlaces_nonempty K p.val
  have he := mem_pPlaces_iff.mp hv
  have hf : v.f = 1 := (mul_eq_one.mp (h v he)).2
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have hc : Fintype.card (𝓞 K ⧸ v.asIdeal) = p.val := by
    rw [← Nat.card_eq_fintype_card]
    change Ideal.absNorm v.asIdeal = _
    rw [v.absNorm_eq, hf, pow_one, he]
  exact ⟨(ZMod.ringEquivOfPrime _ p.property hc).symm.toRingHom.comp (Ideal.Quotient.mk _)⟩

variable [IsGalois ℚ K]

public lemma deg_eq_of_resPrime {v w : FinPlace K}
    (h : v.resPrime = w.resPrime) :
    v.deg = w.deg := by
  have h' : v.asIdeal.under ℤ = w.asIdeal.under ℤ := by
    rw [v.under_int, w.under_int, h]
  unfold FinPlace.deg FinPlace.e FinPlace.f
  have e := fun v : FinPlace K =>
    Ideal.ramificationIdxIn_eq_ramificationIdx (v.asIdeal.under ℤ) v.asIdeal Gal(K/ℚ)
  have f := fun v : FinPlace K =>
    Ideal.inertiaDegIn_eq_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal Gal(K/ℚ)
  rw [← e v, ← f v, h', e w, f w]

public lemma splits_iff_deg {p : Nat.Primes} {v : FinPlace K} (hv : v.resPrime = p) :
    Splits K p ↔ v.deg = 1 :=
  ⟨fun h => h v hv, fun h _ hw => (deg_eq_of_resPrime (hw.trans hv.symm)).trans h⟩

variable (K)

/-- Identity Frobenius mass detects split primes. -/
public lemma mass_one (p : Nat.Primes) :
    mass (1 : Gal(K/ℚ)) p = if Splits K p then 1 else 0 := by
  rw [mass, frobPlaces, Finset.sum_filter]
  rw [← sum_weight_pPlaces K p, Finset.ite_sum_zero]
  exact Finset.sum_congr rfl fun v hv => by
    simp only [isFrob_one_iff, splits_iff_deg (mem_pPlaces_iff.mp hv)]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
