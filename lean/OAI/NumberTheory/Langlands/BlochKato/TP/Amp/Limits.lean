module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Weight
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Classical weight bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Amp

open Analysis.Langlands

open Filter
open scoped NNReal

lemma w_gap {j k : ℕ} (h : j < k) : w j * g k ^ 4 ≤ w k := by
  cases k with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ k =>
    rw [w_succ k]
    exact mul_le_mul_left (w_mono (Nat.le_of_lt_succ h)) _

lemma g_le_w {k : ℕ} (hk : k ≠ 0) : g k ≤ w k := by
  have := w_gap (Nat.pos_of_ne_zero hk)
  rw [w_zero, one_mul] at this
  exact (le_self_pow₀ (one_le_g k) (by decide : 4 ≠ 0)).trans this

lemma g_beats_real (c : ℝ) (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, c * ((2 : ℝ)^k)^d ≤ g k := by
  apply Growth.atTopNat
  intro U _ h
  change ∀ᶠ k : ℕ in U.f, c * ((2 : ℝ)^k)^d ≤ Real.exp (Real.exp (Real.sqrt k))
  growth +allPairs [h]

lemma g_beats (c : ℝ≥0) (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, c * (2^k)^d ≤ g k := by
  filter_upwards [g_beats_real c d] with k hk
  exact_mod_cast hk

lemma g_tendsto : Tendsto g atTop atTop := by
  apply tendsto_atTop.mpr
  intro c
  simpa only [pow_zero, mul_one] using g_beats c 0

lemma w_tendsto : Tendsto w atTop atTop := by
  apply tendsto_atTop_mono' _ _ g_tendsto
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact g_le_w hk.ne'

end OAI.NumberTheory.Langlands.BlochKato.TP.Amp
