module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Valp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The pitch (normalized additive valuation, vanishing also at zero)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps



variable (p : Nat.Primes) {K : Type*} [NormedField K]

/-- `-log‖x‖/log p`; zero also at zero. -/
def pitch (x : K) : ℝ := -Real.log ‖x‖ / Real.log (p : ℕ)

lemma log_prime_pos : 0 < Real.log (p : ℕ) :=
  Real.log_pos (by exact_mod_cast p.2.one_lt)

lemma valp_eq_pitch [IsUltrametricDist K] {x : K} (hx : x ≠ 0) :
    Common.Hodge.valp p x = ↑(pitch p x) :=
  Common.Hodge.valp_of_ne_zero p hx

@[simp] lemma pitch_zero : pitch p (0 : K) = 0 := by simp [pitch]

@[simp] lemma pitch_one : pitch p (1 : K) = 0 := by simp [pitch]

@[simp] lemma pitch_neg (x : K) : pitch p (-x) = pitch p x := by simp [pitch]

lemma pitch_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    pitch p (x*y) = pitch p x + pitch p y := by
  unfold pitch
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy), neg_add, add_div]

lemma pitch_inv (x : K) : pitch p x⁻¹ = -pitch p x := by
  simp [pitch, neg_div]

lemma pitch_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    pitch p (x/y) = pitch p x - pitch p y := by
  rw [div_eq_mul_inv, pitch_mul p hx (inv_ne_zero hy), pitch_inv, sub_eq_add_neg]

lemma pitch_prod {ι : Type*} {s : Finset ι} {f : ι → K} (hf : ∀ i ∈ s, f i ≠ 0) :
    pitch p (∏ i ∈ s, f i) = ∑ i ∈ s, pitch p (f i) := by
  unfold pitch
  rw [norm_prod, Real.log_prod (fun i hi => norm_ne_zero_iff.mpr (hf i hi)),
    ← Finset.sum_neg_distrib]
  simp only [div_eq_mul_inv, Finset.sum_mul]

lemma pitch_pow (x : K) (n : ℕ) : pitch p (x^n) = n * pitch p x := by
  simp [pitch, norm_pow, neg_div, ← mul_div_assoc]

lemma pitch_zpow (x : K) (n : ℤ) : pitch p (x^n) = n * pitch p x := by
  simp [pitch, norm_zpow, Real.log_zpow, neg_div, ← mul_div_assoc]

lemma pitch_algebraMap (L : Type*) [NormedField L] [NormedAlgebra K L] (x : K) :
    pitch p (algebraMap K L x) = pitch p x := by
  unfold pitch
  rw [norm_algebraMap']

lemma pitch_padic (x : ℚ_[p]) : pitch p x = Padic.valuation x := by
  by_cases hx : x = 0
  · simp [hx]
  unfold pitch
  rw [Padic.norm_eq_zpow_neg_valuation hx, Real.log_zpow, Int.cast_neg,
    neg_mul, neg_neg, mul_div_cancel_right₀ _ (log_prime_pos p).ne']

@[simp] lemma pitch_p [NormedAlgebra ℚ_[p] K] : pitch p (p : K) = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] K), pitch_algebraMap, pitch_padic,
    Padic.valuation_p, Int.cast_one]

lemma norm_eq_pitch {x : K} (hx : x ≠ 0) :
    ‖x‖ = ((p : ℕ) : ℝ) ^ (-pitch p x) := by
  unfold pitch
  rw [Real.rpow_def_of_pos (by exact_mod_cast p.2.pos), ← neg_div, neg_neg,
    mul_div_cancel₀ _ (log_prime_pos p).ne', Real.exp_log (norm_pos_iff.mpr hx)]

lemma pitch_le_pitch {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    pitch p x ≤ pitch p y ↔ ‖y‖ ≤ ‖x‖ := by
  unfold pitch
  rw [div_le_div_iff_of_pos_right (log_prime_pos p), neg_le_neg_iff,
    Real.log_le_log_iff (norm_pos_iff.mpr hy) (norm_pos_iff.mpr hx)]

lemma pitch_congr {L : Type*} [NormedField L] {x : K} {y : L}
    (h : ‖x‖ = ‖y‖) : pitch p x = pitch p y := by
  unfold pitch; rw [h]

/-- Additive character on units. -/
def pitchHom : Kˣ →* Multiplicative ℝ where
  toFun x := Multiplicative.ofAdd (pitch p x.val)
  map_one' := congrArg Multiplicative.ofAdd (pitch_one p)
  map_mul' x y := congrArg Multiplicative.ofAdd (pitch_mul p x.ne_zero y.ne_zero)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
