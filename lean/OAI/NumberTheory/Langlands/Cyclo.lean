module

public import OAI.NumberTheory.Langlands.FinPlace.Place
public import Mathlib.NumberTheory.Cyclotomic.Basic

import OAI.NumberTheory.Langlands.FinPlace.Absolute
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

/-!
# Cyclotomic label fields

Also: including the fixed field of level 168 is a sufficient condition for
all decomposition groups to be proper.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GField

variable (n : ℕ)

section
attribute [local instance high] CyclotomicField.algebra

private theorem exists_cyclo : ∃ K : GField, IsCyclotomicExtension {n} ℚ K := by
  let ι := ClosureHom.of (algebraMap ℚ (CyclotomicField n ℚ))
  let e : CyclotomicField n ℚ ≃ₐ[ℚ] (LField.of ι) :=
    AlgEquiv.ofRingEquiv (f := LField.ofEquiv ι)
      (DFunLike.congr_fun (Subsingleton.elim
        ((LField.ofEquiv ι).toRingHom.comp (algebraMap ℚ _)) (algebraMap ℚ _)))
  have := IsCyclotomicExtension.equiv {n} ℚ _ e
  exact ⟨⟨LField.of ι, IsCyclotomicExtension.isGalois {n} ℚ _⟩, this⟩

end

/-- The located cyclotomic extension at level `n`. -/
def cyclo : GField := (exists_cyclo n).choose

instance : IsCyclotomicExtension {n} ℚ (cyclo n) :=
  (exists_cyclo n).choose_spec

variable [NeZero n]

theorem d_cyclo : (cyclo n).d = n.totient :=
  IsCyclotomicExtension.Rat.finrank ..

theorem exists_primitive : ∃ x : cyclo n, IsPrimitiveRoot x n :=
  ⟨_, IsCyclotomicExtension.zeta_spec n ℚ _⟩

theorem mem_U_cyclo (σ : AbsGal ℚ) :
    σ ∈ (cyclo n).U ↔ ∀ x, x ^ n = 1 → σ x = x := by
  rw [LField.mem_U]
  constructor
  · intro h x hx
    obtain ⟨ζ, hζ⟩ := exists_primitive n
    obtain ⟨i, -, rfl⟩ :=
      (hζ.map_of_injective (cyclo n).emb.injective).eq_pow_of_pow_eq_one hx
    rw [map_pow, h]
  · intro h x
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_
      (IsCyclotomicExtension.adjoin_roots (S := {n}) (A := ℚ) x)
    · rintro y ⟨m, hm, -, hy⟩
      obtain rfl : m = n := hm
      apply h
      rw [← map_pow, hy, map_one]
    · intro q
      have e := (cyclo n).emb.toRatAlgHom.commutes q
      change (cyclo n).emb _ = _ at e
      rw [e, σ.commutes]
    · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
    · intro x y _ _ hx hy; rw [map_mul, map_mul, hx, hy]

theorem cyclo_le (K : GField) :
    cyclo n ≤ K ↔ ∃ x : K, IsPrimitiveRoot x n := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_primitive n
    exact ⟨_, hx.map_of_injective (incl h).injective⟩
  · rintro ⟨ζ, hζ⟩
    rw [← toLField_le, ← LField.U_le]
    intro σ hσ
    rw [mem_U_cyclo]
    intro x hx
    obtain ⟨i, -, rfl⟩ := (hζ.map_of_injective K.emb.injective).eq_pow_of_pow_eq_one hx
    rw [map_pow, LField.mem_U.mp hσ]

variable {n} in
omit [NeZero n] in
theorem cyclo_mono {m : ℕ} [NeZero m] (h : n ∣ m) : cyclo n ≤ cyclo m := by
  have : NeZero n := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne _) h⟩
  rw [← toLField_le, ← LField.U_le]
  intro σ hσ
  rw [mem_U_cyclo] at hσ ⊢
  intro x hx
  apply hσ
  obtain ⟨k, hk⟩ := h
  show x ^ m = 1
  exact (congrArg (x ^ ·) hk).trans (by rw [pow_mul, hx, one_pow])

end OAI.NumberTheory.Langlands.GField

namespace OAI.NumberTheory.Langlands.FinPlace

section

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

private lemma liesOver_span :
    v.asIdeal.LiesOver (Ideal.span {(v.p.val : ℤ)}) := by
  have hp0 : Ideal.span {(v.p.val : ℤ)} ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr v.p.property.ne_zero)
  have hp : (Ideal.span {(v.p.val : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr v.p.property.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp v.p.property)).isMaximal hp0
  constructor
  apply hp.eq_of_le Ideal.IsPrime.ne_top'
  simpa only [Ideal.span_singleton_le_iff_mem, Ideal.mem_under, map_natCast] using v.p_mem

private lemma inertiaDeg_int :
    v.inertiaDeg ℚ = v.asIdeal.inertiaDeg ℤ := by
  have := v.liesOver_span
  rw [inertiaDeg_rat]
  apply (pow_right_strictMono₀ v.p.property.one_lt).injective
  refine v.q_eq.symm.trans ?_
  have h := Ideal.absNorm_pow_inertiaDeg (Ideal.span {(v.p.val : ℤ)}) v.asIdeal
  rw [Ideal.absNorm_span_natCast, Module.finrank_self, pow_one] at h
  exact h.symm

end

open GField
variable {n : ℕ} (v : FinPlace (cyclo n))

theorem ramIdx_cyclo (hp : ¬ v.p.val ∣ n) :
    v.ramIdx ℚ = 1 := by
  have : NeZero n := ⟨fun h => hp (dvd_zero _ |>.trans (dvd_of_eq h.symm))⟩
  have := v.liesOver_span
  have := Fact.mk v.p.property
  rw [ramIdx_rat, absRamIdx_eq]
  exact IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd _ _ _ hp

theorem unram_cyclo (v : FinPlace ℚ) (hp : ¬ v.p.val ∣ n) : v.Unram (cyclo n) := by
  intro w hw
  apply ramIdx_cyclo
  rwa [← p_restrict w (algebraMap ℚ _), hw]

theorem inertiaDeg_cyclo (hp : ¬ v.p.val ∣ n) :
    v.inertiaDeg ℚ = orderOf (v.p.val : ZMod n) := by
  have : NeZero n := ⟨fun h => hp (dvd_zero _ |>.trans (dvd_of_eq h.symm))⟩
  have := v.liesOver_span
  have := Fact.mk v.p.property
  rw [inertiaDeg_int]
  exact IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd _ _ _ hp

theorem ramIdx_cyclo_prime_pow {p : Nat.Primes} {k : ℕ}
    (v : FinPlace (cyclo (p.val ^ (k + 1)))) (hp : v.p = p) :
    v.ramIdx ℚ = p.val ^ k * (p.val - 1) := by
  have := v.liesOver_span
  rw [hp] at this
  have := Fact.mk p.property
  rw [ramIdx_rat, absRamIdx_eq]
  exact IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime_pow _ _ _ _

theorem pow_dvd_ramIdx {K : GField} {p : Nat.Primes} {k : ℕ}
    (v : FinPlace K) (hp : v.p = p) (h : cyclo (p.val ^ (k + 1)) ≤ K) :
    p.val ^ k ∣ v.ramIdx ℚ :=
  dvd_trans (by rw [ramIdx_cyclo_prime_pow _ ((p_below v h).trans hp)]; exact dvd_mul_right ..)
    (v.ramIdx_below_dvd h)

variable {K K₀ : GField}

theorem decomp_ne_top_of_below (v : FinPlace K) (h : K₀ ≤ K)
    (hd : (v.below h).decomp ℚ ≠ ⊤) : v.decomp ℚ ≠ ⊤ := by
  intro ht
  apply hd
  rw [← v.map_res_decomp, ht, Subgroup.map_top_of_surjective _ (surjective_res _)]

private theorem decomp_ne_aux [NeZero n] (hp : ¬ v.p.val ∣ n)
    {m : ℕ} (hm : 0 < m) (he : (v.p.val : ZMod n) ^ m = 1) (hlt : m < n.totient) :
    v.decomp ℚ ≠ ⊤ := by
  intro heq
  have hd := v.card_decomp ℚ
  rw [heq, Subgroup.card_top, card_G, d_cyclo,
    ramIdx_cyclo _ hp, inertiaDeg_cyclo _ hp, one_mul] at hd
  exact (Nat.le_of_dvd hm (orderOf_dvd_of_pow_eq_one he)).not_gt (hd ▸ hlt)

private theorem decomp_ne_eight (v : FinPlace (cyclo 8)) (hp : v.p.val ≠ 2) :
    v.decomp ℚ ≠ ⊤ := by
  obtain ⟨k, hk⟩ := v.p.property.odd_of_ne_two hp
  refine v.decomp_ne_aux ?_ (show 0 < 2 from by decide) ?_ ?_
  · intro h
    have h2 : v.p.val ∣ 2 := v.p.property.dvd_of_dvd_pow (n := 3) h
    exact hp ((Nat.prime_dvd_prime_iff_eq v.p.property Nat.prime_two).mp h2)
  · rw [hk]
    push_cast
    exact (by decide : ∀ x : ZMod 8, (2 * x + 1) ^ 2 = 1) _
  · change 2 < Nat.totient (2 ^ (2 + 1))
    rw [Nat.totient_prime_pow_succ Nat.prime_two]
    decide

private theorem decomp_ne_seven (v : FinPlace (cyclo 7)) (hp : v.p.val = 2) :
    v.decomp ℚ ≠ ⊤ := by
  refine v.decomp_ne_aux ?_ (show 0 < 3 from by decide) ?_ ?_
  · rw [hp]; decide
  · rw [hp]; decide
  · rw [Nat.totient_prime (by decide : Nat.Prime 7)]
    decide

theorem decomp_ne_top (v : FinPlace K) (h : cyclo 168 ≤ K) : v.decomp ℚ ≠ ⊤ := by
  by_cases hp : v.p.val = 2
  · apply v.decomp_ne_top_of_below ((cyclo_mono (by decide : 7 ∣ 168)).trans h)
    exact decomp_ne_seven _ (by rwa [p_below])
  · apply v.decomp_ne_top_of_below ((cyclo_mono (by decide : 8 ∣ 168)).trans h)
    exact decomp_ne_eight _ (by rwa [p_below])

end OAI.NumberTheory.Langlands.FinPlace
