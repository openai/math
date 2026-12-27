module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Statements
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Closure
import Mathlib.NumberTheory.Primorial
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Basic

/-!
# Logarithmic discriminant price and logarithmic cutoff
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard

open Abelian Trace BSD BSD.Common

namespace Lift

open Module NumberField Real Filter

variable (N : Type) [Field N] [NumberField N]

lemma le_discr (p : Nat.Primes) (hp : (p : ℤ) ∣ discr N) :
    p.val ≤ (discr N).natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero N))
    (by simpa using Int.natAbs_dvd_natAbs.mpr hp)

lemma log_discr_bound [IsGalois ℚ N] (d : ℕ)
    (hd : finrank ℚ N ≤ d)
    (X : ℝ) (hx : d ≤ X)
    (hp : ∀ p : Nat.Primes, (p : ℤ) ∣ discr N → (p.val : ℝ) ≤ log X) :
    log |(discr N : ℝ)| ≤ d * (1 + log 4) * log X := by
  have hd1 : 1 ≤ d := Nat.succ_le_of_lt (finrank_pos.trans_le hd)
  have hx1 : 1 ≤ X := le_trans (by exact_mod_cast hd1) hx
  have h := discr_bound N hd (primorial_pos ⌊log X⌋₊)
    (fun p h ↦ p.prop.dvd_primorial_iff.mpr (Nat.le_floor (hp p h)))
  have dis : (0 : ℝ) < |(discr N : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero N)
  refine le_trans (b := log (((d : ℝ) * 4 ^ ⌊log X⌋₊)^d)) (log_le_log dis ?_) ?_
  · rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast h.trans (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left d (primorial_le_four_pow _)) d)
  · calc
      _ ≤ d * (log X + log X * log 4) := by
        rw [log_pow, log_mul (by positivity) (by positivity), log_pow]
        have : 0 ≤ log 4 := log_nonneg (by norm_num)
        gcongr
        exact Nat.floor_le (log_nonneg hx1)
      _ = _ := by ring

lemma eventually_lt (K : Set ℝ) (hs : IsCompact K) :
    ∀ᶠ X in atTop, ∀ n : ℕ, 2 ≤ n → Sums.logAt X n ∈ K → log X < (n : ℝ) := by
  obtain ⟨a, ha⟩ := hs.bddBelow
  have h : Tendsto (fun X ↦ log X / X) atTop (nhds 0) := by
    simpa using (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop 0, h.eventually (gt_mem_nhds (exp_pos a))] with X hx hx' n hn hn'
  rw [← div_lt_div_iff_of_pos_right hx, ← Sums.logAt_exp hx hn]
  exact hx'.trans_le (exp_le_exp.mpr (ha hn'))

end Lift

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard
