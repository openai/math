module

public import OAI.NumberTheory.Beal.Spectral
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import OAI.NumberTheory.Transcendence.Arith.Place.Padic
import Mathlib.NumberTheory.NumberField.Discriminant.Different

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.Taper

open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]

theorem radical_of_unramified {p : ℕ} (hp : p.Prime)
    (hu : ¬(p : ℤ) ∣ discr K) : IsRadical (p : 𝓞 K) := by
  have hun := (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
    (Nat.prime_iff_prime_int.mp hp)).mp hu
  intro n x h
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  suffices ht : IsIntegral ℤ ((x : K) / p) by
    exact ⟨⟨_,ht⟩, RingOfIntegers.ext (by exact (mul_div_cancel₀ _ hp0).symm)⟩
  rw [FinPlace.isIntegral_iff]
  intro w
  rw [map_div₀, div_le_one (w.abv.pos hp0)]
  by_cases hw : w.resPrime.val = p
  · subst p
    have he : w.e = 1 := hun.ramificationIdx_eq_one ⟨w.under_int.symm⟩
    have hs : w.step = w.resPrime.val := by simpa only [he, pow_one] using w.step_pow_e
    have hx : x ∈ w.asIdeal := by
      apply Ideal.IsPrime.mem_of_pow_mem inferInstance n
      obtain ⟨y, hy⟩ := h
      rw [hy]
      exact Ideal.mul_mem_right _ _ w.resPrime_mem
    rw [w.abv_resPrime]
    simpa [hs] using (w.mem_pow_iff x 1).mp (by simpa)
  · have : w.abv p = 1 := by
      simpa using (w.abv_eq_one_iff (p : 𝓞 K)).mpr (by rwa [w.prime_mem_iff p hp])
    rw [this]
    exact w.abv_le_one x

structure Aux (s : Input K) (v : FinPlace K) (y : Fin 2) : Prop where
  unram : v.abv (discr K) = 1
  simple : s.band.hi ≤ v.resPrime.val * s.band.lo
  large : s.band.hi ≤ Real.log v.resPrime.val
  unit : v.abv (s.x y) = 1

theorem Aux.radical {s : Input K} {v : FinPlace K} {y : Fin 2} (h : Aux s v y) :
    IsRadical (v.resPrime.val : 𝓞 K) := by
  apply radical_of_unramified v.resPrime.property
  rw [← v.intCast_mem, ← v.abv_eq_one_iff]
  simpa using h.unram

theorem Aux.unit_slot {s : Input K} {v : FinPlace K} {y : Fin 2} (h : Aux s v y)
    (τ : Gal(K/ℚ)) : v.abv (τ⁻¹ ((s.L (s.slot τ) y) : K)) = 1 := by
  rw [s.slot_eq]
  simpa using h.unit

theorem exists_aux (s : Input K) : ∃ v y, Aux s v y := by
  obtain ⟨y,hy⟩ : ∃ y, s.x y ≠ 0 := by
    by_contra! h; exact s.x_ne_zero (funext h)
  -- Choose one place for each rational prime.
  have ex (p : Nat.Primes) : ∃ v : FinPlace K, v.resPrime.val = p.val := by
    have : Fact p.val.Prime := ⟨p.property⟩
    exact ⟨_,(Classical.ofNonempty : PPlace K p.val).property⟩
  choose v hv using ex
  have inj : Function.Injective v := fun p q e => Subtype.ext (by rw [← hv p, ← hv q, e])
  have good (x : K) (hx : x ≠ 0) : ∀ᶠ p in cofinite, (v p).abv x = 1 :=
    inj.tendsto_cofinite.eventually (Place.eventually_iff_fin.mp (Place.eventually_one hx))
  have large : Tendsto (fun p : Nat.Primes => (p.val : ℝ)) cofinite atTop :=
    tendsto_natCast_atTop_atTop.comp (by
      rw [← Nat.cofinite_eq_atTop]
      exact Subtype.val_injective.tendsto_cofinite)
  have discr_ne : (discr K : K) ≠ 0 := Int.cast_ne_zero.mpr (discr_ne_zero K)
  have x_ne : (s.x y : K) ≠ 0 := by exact_mod_cast hy
  suffices h : ∀ᶠ p in cofinite, Aux s (v p) y by
    obtain ⟨p,hp⟩ := h.exists
    exact ⟨_,_,hp⟩
  filter_upwards [good _ discr_ne, good _ x_ne,
    large.eventually (eventually_ge_atTop (s.band.hi / s.band.lo)),
    (Real.tendsto_log_atTop.comp large).eventually (eventually_ge_atTop s.band.hi)]
    with p hu hx hp he
  exact ⟨hu, by rw [hv]; exact (div_le_iff₀ s.band.pos).mp hp, by rw [hv]; exact he, hx⟩

end OAI.NumberTheory.Beal.Calibration.Taper
