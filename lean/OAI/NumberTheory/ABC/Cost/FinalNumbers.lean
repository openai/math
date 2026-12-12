module

public import OAI.NumberTheory.ABC.Cost.MarkedSpec
import OAI.NumberTheory.ABC.Cost.Geometry
import OAI.NumberTheory.ABC.Cost.MarkedTools
import OAI.NumberTheory.ABC.ScaleLogs
import OAI.NumberTheory.ABC.ScalePower

/-!
# The contradiction in numbers

Set Δ = n S^120. All comparisons of costs will be relative to the
following reference level:
stack benchmark P + packet-wire cost + wire cost AT * log m
(m distinguished-position choices).

* Ideal: loss ≤ 3Δ on stack, gain ≥ 10Δ from the AMT bonus over
  wire cost.
* Actual test: no loss on stack, additional wire cost ≤ Δ (ambient
  space instead of packet).
* Errors: saving n S^180 overwhelms even paying for m at full width
  instead of AT.
* Marked tensor fee, binary sums and recovery toll: small.
-/

namespace OAI.NumberTheory.ABC.Cost.Final

open OAI.NumberTheory.Transcendence.Tensor Real

variable (σ : Scale)

local notation "AT" => dist σ.scene.A σ.scene.T
local notation "w" => Flat.width σ.scene.sites
local notation "Δ" => ((σ.n : ℝ) * σ.S ^ 120)

private lemma one : 1 ≤ Δ :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast σ.hn) (one_le_pow₀ σ.one_le_S)

private lemma span : AT + 2 ≤ σ.S ^ 21 := by
  rw [Scene.dist_AT]
  calc
    _ ≤ 5 * σ.scene.g := by linarith only [σ.scene.gone]
    _ ≤ _ := σ.mul_power_le (by norm_num) (by decide)

public lemma width : w + 1 ≤ σ.S ^ 21 := by
  have : σ.scene.t ^ 2 ≤ 1 := by
    nlinarith only [σ.scene.th.1, σ.scene.th.2]
  linear_combination σ.scene.width_upper + this + span σ

private lemma fee : markingCost σ ≤ 2 * Δ := by
  have := σ.one_le_S
  rw [markingCost, Scale.zeta, one_div, div_inv_eq_mul, two_mul]
  refine add_le_add (one σ) ?_
  calc
    _ ≤ σ.S ^ 21 * 300 * σ.S := by gcongr; exact width σ
    _ = 300 * σ.S ^ 22 := by ring
    _ ≤ σ.S ^ 120 := σ.mul_power_le (by norm_num) (by decide)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast σ.hn)

private lemma bit : w * log 2 ≤ Δ := by
  have := σ.one_le_S
  calc
    _ ≤ σ.S ^ 21 * 1 := mul_le_mul
      (by linarith only [width σ])
      (by linarith only [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)])
      (log_nonneg (by norm_num)) (by positivity)
    _ ≤ σ.S ^ 120 := by rw [mul_one]; gcongr; decide
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast σ.hn)

/-- Wire premium. -/
private lemma premium : AT * (σ.n * σ.S ^ 5) ≤ Δ := by
  have := σ.one_le_S
  calc
    _ ≤ σ.S ^ 21 * (σ.n * σ.S ^ 5) := by gcongr; linarith only [span σ]
    _ = σ.n * σ.S ^ 26 := by ring
    _ ≤ Δ := by gcongr; decide

private lemma rate : σ.scene.t ^ 2 * σ.B = σ.S ^ 120 := by
  have := σ.S_pos
  change (1 / σ.S ^ 40) ^ 2 * σ.S ^ 200 = _
  field_simp

/-- Ideal gain at m = mstar. -/
private lemma gain :
    AT * log σ.mstar + 10 * Δ ≤ Flat.width {σ.scene.A, σ.scene.M, σ.scene.T} * log σ.mstar := by
  have : 0 ≤ log σ.mstar := log_natCast_nonneg _
  linear_combination
    log σ.mstar * σ.scene.width_lower +
    (σ.scene.t ^ 2 / 10) * σ.le_log_mstar -
    10 * (σ.n : ℝ) * rate σ

/-- Cost of paying full width at m = mstar. -/
private lemma full : w * log σ.mstar ≤ AT * log σ.mstar + σ.n * σ.S ^ 180 := by
  have : 0 ≤ log σ.mstar := log_natCast_nonneg _
  have small : 101 * σ.S ^ 120 ≤ σ.S ^ 180 := σ.mul_power_le (by norm_num) (by decide)
  linear_combination
    log σ.mstar * σ.scene.width_upper +
    σ.scene.t ^ 2 * σ.log_mstar_le +
    101 * (σ.n : ℝ) * rate σ + (σ.n : ℝ) * small

/-- Activation gives the opposite (weak) inequality. Here b and v
stand for log packet and log ambient dimensions respectively. -/
public theorem mismatch {u P v b : ℝ} (hu : u ≤ P) (hv : v ≤ σ.n * σ.S ^ 5 + b) :
    markingCost σ +
        max
          (u + AT * log σ.mstar + AT * v)
          (P + AT * b - σ.n * σ.S ^ 180 + w * (log σ.mstar + log 2)) +
        2 * w * log 2 + 1 <
      P - 3 * σ.n * σ.S ^ 120 +
        Flat.width {σ.scene.A, σ.scene.M, σ.scene.T} * log σ.mstar + AT * b := by
  have upper :
      max
        (u + AT * log σ.mstar + AT * v)
        (P + AT * b - σ.n * σ.S ^ 180 + w * (log σ.mstar + log 2)) ≤
      P + AT * b + AT * log σ.mstar + Δ :=
    max_le
      (by linear_combination hu + AT * hv + premium σ)
      (by linear_combination full σ + bit σ)
  have gap : 0 < Δ := zero_lt_one.trans_le (one σ)
  linear_combination fee σ + upper + 2 * bit σ + one σ + gap + gain σ

end OAI.NumberTheory.ABC.Cost.Final

namespace OAI.NumberTheory.ABC.Cost

/-- A price range of at most `3 * σ.n * σ.S ^ 120` forces a small increment.
Apply the classical pigeonhole estimate to twice the price. -/
public lemma small_step {σ : Scale} (f : ℕ → ℝ)
    (bd : f σ.N - f 1 ≤ 3 * σ.n * σ.S ^ 120) :
    ∃ i : Fin σ.N, 1 ≤ i.val ∧ f (i.val + 1) ≤ f i.val + 1 / (2 * σ.mstar) := by
  have hs := σ.one_le_S
  have hm : (0 : ℝ) < σ.mstar := Nat.cast_pos.mpr σ.mstar_pos
  obtain ⟨i, hi, step⟩ := markedTensor_pigeonhole (N := σ.N) σ.one_le_nB
    (by rw [← mul_assoc]; exact Nat.le_ceil _) (fun j => 2 * f j) (by
      calc
        _ ≤ 6 * σ.n * σ.S ^ 120 := by linear_combination 2 * bd
        _ ≤ 100 * (σ.n * σ.B) := by rw [← mul_assoc]; unfold Scale.B; gcongr <;> norm_num)
  specialize step σ.mstar hm.le (by rw [← mul_assoc]; exact σ.mstar_le)
  refine ⟨i, hi, ?_⟩
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linear_combination step

end OAI.NumberTheory.ABC.Cost
