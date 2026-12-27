module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.TameCyclo
import Mathlib.Analysis.Normed.Ring.Ultra
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.TameRootFacts

/-!
# Fundamental characters evaluated at a tame generator
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open BSD.Common
open scoped LocalNorm

variable {q : Nat.Primes}

private abbrev E (q : Nat.Primes) := AlgebraicClosure ℚ_[q]

private lemma norm_q (q : Nat.Primes) : ‖(q.val : E q)‖ = (q.val : ℝ)⁻¹ := by
  simpa only [map_natCast, Padic.norm_p] using norm_algebraMap' (E q) (q.val : ℚ_[q])

lemma fixes_root {σ : Gq q} (hσ : σ ∈ Iq q) {m : ℕ} (hm : ¬ q.val ∣ m)
    {x : AlgebraicClosure ℚ_[q]} (hx : x ^ m = 1) : σ x = x := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  have := NeZero.mk hm0
  rw [cycMod_spec _ hx, cycMod_Iq hm hσ, Units.val_one]
  rw [← Nat.cast_one (R := ZMod m), ZMod.val_natCast, ← pow_eq_pow_mod 1 hx, pow_one]

lemma wild_fixes_root {w : Gq q} (hw : w ∈ Wq q) {m : ℕ} (hm : ¬ q.val ∣ m)
    {x : AlgebraicClosure ℚ_[q]} (hx : w (x ^ m) = x ^ m) :
    w x = x := by
  by_cases h0 : x = 0
  · rw [h0,map_zero]
  have hz : (w x / x) ^ m = 1 := by rw [div_pow, ← map_pow,hx,div_self (pow_ne_zero _ h0)]
  have hp (n : ℕ) : (w x / x) ^ n = (w ^ n) x / x := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; exact (div_self h0).symm
    | succ n ih =>
      rw [pow_succ,ih,← fixes_root ((Iq q).pow_mem (Wq_le _ hw) n) hm hz,
        map_div₀,pow_succ]
      change _ = (w ^ n) (w x) / x
      rw [mul_comm,div_mul_div_cancel₀ ((map_ne_zero (w ^ n)).mpr h0)]
  obtain ⟨n,hn⟩ := ((Wq_tendsto hw).eventually (gal_eventually_one x)).exists
  have hh : (w x / x) ^ (q.val ^ n) = 1 := by rw [hp,hn,div_self h0]
  have h := pow_gcd_eq_one.mpr ⟨hh,hz⟩
  rw [((q.2.coprime_iff_not_dvd.mpr hm).pow_left n).gcd_eq_one,pow_one] at h
  exact (div_eq_one_iff_eq h0).mp h

lemma IsTameGen.root {τ : Gq q} (ht : IsTameGen τ) {m : ℕ} (hm : ¬ q.val ∣ m)
    {π : AlgebraicClosure ℚ_[q]} (hπ : π ^ m = q.val) :
    IsPrimitiveRoot (τ π / π) m := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  have hq : (q.val : E q) ≠ 0 := by exact_mod_cast q.2.ne_zero
  have hπ0 : π ≠ 0 := by rintro rfl; exact hq (hπ.symm.trans (zero_pow hm0))
  constructor
  · rw [div_pow, ← map_pow,hπ,map_natCast, div_self hq]
  intro n hn
  have hi : ∀ σ ∈ Iq q, σ (π ^ n) = π ^ n := by
    let S := MulAction.stabilizer (Gq q) (π ^ n)
    refine fun _ h => ht.le S ?_ ?_ ?_ h
    · exact S.isClosed_of_isOpen (stabilizer_isOpen_of_isIntegral _)
    · change τ (π ^ n) = π ^ n
      rw [div_pow,← map_pow] at hn
      exact (div_eq_one_iff_eq (pow_ne_zero _ hπ0)).mp hn
    · intro w hw
      change w (π ^ n) = π ^ n
      rw [map_pow,wild_fixes_root hw hm (by rw [hπ,map_natCast])]
  obtain ⟨y,hy⟩ := norm_inertia_fixed (π ^ n) hi
  have hy0 : y ≠ 0 :=
    norm_ne_zero_iff.mp (hy ▸ norm_ne_zero_iff.mpr (pow_ne_zero _ hπ0))
  have he : (q.val : ℝ) ^ (-(n:ℤ)) = (q.val : ℝ) ^ (-(m * Padic.valuation y)) := by
    rw [zpow_neg,zpow_natCast,← inv_pow,← norm_q,
      mul_comm (m:ℤ), ← neg_mul,zpow_mul,zpow_natCast,
      ← Padic.norm_eq_zpow_neg_valuation hy0, ←hy,← norm_pow (π ^ n),
      ← pow_mul,mul_comm n m,pow_mul,hπ,norm_pow]
  have hqr : (1 : ℝ) < (q.val : ℝ) := by exact_mod_cast q.2.one_lt
  have he' := neg_inj.mp ((zpow_right_strictMono₀ hqr).injective he)
  exact_mod_cast (show (m:ℤ) ∣ (n:ℤ) from ⟨_,he'⟩)

lemma ratio_close {σ : Gq q} (hσ : σ ∈ Iq q)
    {x y : AlgebraicClosure ℚ_[q]} (h : ‖x‖ = ‖y‖) :
    ‖σ x / x - σ y / y‖ < 1 := by
  by_cases hx : x = 0
  · rw [hx,norm_zero,eq_comm,norm_eq_zero] at h
    simp [hx,h]
  have hy : y ≠ 0 := by rw [← norm_ne_zero_iff, ← h]; exact norm_ne_zero_iff.mpr hx
  have hi := hσ (x/y) (by rw [norm_div,h,div_self (norm_ne_zero_iff.mpr hy)])
  have he : σ x / x - σ y / y = (σ (x/y) - x/y) * (σ y / x) := by
    have hay : σ y ≠ 0 := by simpa using hy
    rw [map_div₀]
    field_simp
  rwa [he,norm_mul,norm_div,σ.norm_apply,h,div_self (norm_ne_zero_iff.mpr hy),mul_one]

private lemma norm_sub_le (x y : E q) : ‖x-y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_eq_add_neg,norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

private lemma one_sub_pow {ζ : E q} (hm : ‖1 - ζ‖ < 1) (h : 1 - ζ ≠ 0) (n : ℕ) :
    ‖(1 - ζ ^ n)/(1 - ζ) - (n : E q)‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : (1 - ζ ^ (n+1))/(1 - ζ) - ((n : E q) + 1) =
        ((1 - ζ ^ n)/(1 - ζ) - (n:E q)) * ζ - n * (1 - ζ) := by
      rw [pow_succ]
      field_simp
      ring
    have hz : ‖ζ‖ ≤ 1 := by
      rw [← sub_sub_self (1 : E q) ζ]
      exact (norm_sub_le ..).trans (max_le (by simp) hm.le)
    rw [Nat.cast_succ,he]
    apply (norm_sub_le ..).trans_lt (max_lt _ _)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt ih
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ..)).trans_lt hm

lemma ratio_tameCyclo {σ : Gq q} (hσ : σ ∈ Iq q)
    {x : AlgebraicClosure ℚ_[q]} (hx : ‖x‖ ^ (q.val - 1) = (q.val : ℝ)⁻¹) :
    ‖σ x / x - (tameCyclo q σ).val.val‖ < 1 := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (E q) q.val
  have h1 := (norm_one_sub_root hζ).trans (norm_q q)
  have hclose := ratio_close hσ
    ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (Nat.sub_ne_zero_of_lt q.2.one_lt)).mp
      (hx.trans h1.symm))
  rw [tameCyclo_eq,← sub_add_sub_cancel _ (σ (1-ζ) / (1-ζ))]
  refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hclose ?_)
  rw [map_sub,map_one,cycMod_spec σ hζ.pow_eq_one]
  apply one_sub_pow
  · by_contra! hn
    have := one_le_pow₀ hn (n := q.val-1)
    rw [h1] at this
    exact this.not_gt (inv_lt_one_of_one_lt₀ (by exact_mod_cast q.2.one_lt))
  · exact sub_ne_zero.mpr (hζ.ne_one q.2.one_lt).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
