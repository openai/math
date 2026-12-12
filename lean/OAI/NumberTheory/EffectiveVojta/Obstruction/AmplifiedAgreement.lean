module

public import OAI.NumberTheory.ABC.Witt.Defs
import OAI.NumberTheory.ABC.Witt.JetBasic

/-!
# Amplifying the agreement

An elementary truncated binomial argument (paper eq. probes:amplify).
We have polynomials congruent through some weight `r`. We want
representatives agreeing much deeper, while preserving the disparity in degrees.
The idea is to take the power of the high-degree polynomial exactly. Then the binomial
expansion of this power, using the low-degree polynomial and a correction, can be
truncated at a small cost per power.
-/

public section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {R : Type*} [CommRing R]

/-- Truncated binomial expansion of `g ^ T` about `f`. -/
noncomputable def patchPower (T : ℕ) (cut : ℝ) (f g : R) : R :=
  ∑ m ∈ Finset.range (T + 1),
    if (m : ℝ) ≤ cut then (g - f) ^ m * f ^ (T - m) * T.choose m else 0

variable {σ : Type*}

/-- Extra degree of the correction is charged only `cut` times. -/
theorem deg_patchPower (T : ℕ) (cut : ℝ) {a extra : ℝ} (he : 0 ≤ extra)
    {w : σ → ℝ} {f g : MvPolynomial σ R} (hf : Deg w a f) (hg : Deg w (a + extra) g) :
    Deg w (T * a + cut * extra) (patchPower T cut f g) := by
  refine Deg.sum fun m hm ↦ ?_
  split
  next h =>
    rw [mul_comm _ (Nat.cast _), ← nsmul_eq_mul (T.choose m)]
    have hgf := hg.sub (hf.mono (le_add_of_nonneg_right he))
    refine Deg.smul (((hgf.pow m).mul (hf.pow (T - m))).mono ?_) (T.choose m)
    rw [Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hm))]
    linear_combination extra * h
  · exact Deg.zero

/-- Agreement with the genuine power up to depth growing like `cut`, since the `m`-th
correction is divisible by `(g - f) ^ m`. -/
theorem jet_patchPower (T : ℕ) {p s : ℕ} [Fact p.Prime]
    {cut r : ℝ} (hc : 0 ≤ cut) (hr : 0 ≤ r)
    {z : σ → W p s R} {f g : WP σ s R} (h : Jet z r f g) :
    Jet z (cut * r) (patchPower T cut f g) (g ^ T) := by
  have hpow := add_pow (g - f) f T
  rw [sub_add_cancel] at hpow
  rw [hpow]
  refine Jet.sum fun m _ ↦ ?_
  split
  · exact Jet.refl _
  next hmc =>
    have hm := lt_of_not_ge hmc
    have hm0 : 0 < m := Nat.cast_pos.mp (hc.trans_lt hm)
    have hmz : Jet z (cut * r) ((g - f) ^ m) 0 := by
      rw [Jet, sub_zero, map_pow]
      exact (h.symm.high.pow hm0).mono (mul_le_mul_of_nonneg_right hm.le hr)
    simpa only [zero_mul] using
      ((hmz.mul_right (f ^ (T - m))).mul_right (T.choose m)).symm

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
