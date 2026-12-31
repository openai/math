module

public import OAI.NumberTheory.Langlands.FinPlace.Relative
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import OAI.NumberTheory.Langlands.PlacesRational
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Unramified

/-! Unramifiedness off the discriminant. -/

public section
namespace OAI.NumberTheory.Langlands.FinPlace

open _root_.NumberField

variable {F : Type} [Field F] [NumberField F] (v : FinPlace F) {p : Nat.Primes}

lemma liesOver_val (h : v.p = p) : v.asIdeal.LiesOver (Ideal.span {(p.val : ℤ)}) := by
  -- As in Relative.
  have e : (p.val : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  constructor
  apply (((Ideal.span_singleton_prime e).mpr (Nat.prime_iff_prime_int.mp p.property)).isMaximal
    (mt Ideal.span_singleton_eq_bot.mp e)).eq_of_le Ideal.IsPrime.ne_top'
  simpa only [Ideal.span_singleton_le_iff_mem,Ideal.mem_under,map_natCast,← h] using v.p_mem

lemma ramIdx_rat_eq_int : v.ramIdx ℚ = v.asIdeal.ramificationIdx ℤ := by
  have r := absRamIdx_mul (K := ℚ) (w := v) rfl
  rwa [absRamIdx_rat, one_mul, v.absRamIdx_eq] at r

lemma ramIdx_off (h : ¬ (v.p.val : ℤ) ∣ discr F) : v.ramIdx ℚ = 1 := by
  have := v.liesOver_val rfl
  have u := (not_dvd_discr_iff_isUnramifiedIn F (𝓞 F)
    (Nat.prime_iff_prime_int.mp v.p.property)).mp h
  rw [v.ramIdx_rat_eq_int]
  exact u.ramificationIdx_eq_one this

end OAI.NumberTheory.Langlands.FinPlace
