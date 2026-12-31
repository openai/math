module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Weight
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Amplitude bands beyond the slow weights
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Amp

open Analysis.Langlands

open Filter

open scoped NNReal

structure Band where
  v : ℕ → ℝ≥0
  one : ∀ k, 1 ≤ v k
  mono : Monotone v
  mild : ∀ᶠ k in atTop, (v k : ℝ) ≤ Real.exp (((2 : ℝ)^k) ^ (0.0006 : ℝ))
  covers : ∀ᶠ k in atTop, w k ≤ v k

lemma Band.pos (b : Band) (k : ℕ) : 0 < b.v k := one_pos.trans_le (b.one k)

lemma Band.mild_all (b : Band) :
    ∃ c : ℝ, ∀ k, (b.v k : ℝ) ≤ c * Real.exp (((2 : ℝ)^k) ^ (0.0006 : ℝ)) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp b.mild
  refine ⟨b.v k, fun i => ?_⟩
  rcases le_total i k with h | h
  · apply (NNReal.coe_le_coe.mpr (b.mono h)).trans
    exact le_mul_of_one_le_right (NNReal.coe_nonneg _) (Real.one_le_exp (by positivity))
  · apply (hk i h).trans
    exact le_mul_of_one_le_left (Real.exp_pos _).le (b.one k)

lemma w_mild {ρ : ℝ} (hp : 0 < ρ) :
    ∀ᶠ k in atTop, (w k : ℝ) ≤ Real.exp (((2 : ℝ)^k) ^ ρ) := by
  have h : ∀ᶠ k : ℕ in atTop,
      4 * k * Real.exp (Real.sqrt k) ≤ ((2 : ℝ)^k) ^ ρ := by
    apply Growth.atTopNat
    intro U _ hu
    growth +allPairs [hp, hu]
  filter_upwards [h] with k hk
  apply (Real.log_le_iff_le_exp (NNReal.coe_pos.mpr (w_pos k))).mp
  apply (log_w_le k).trans
  rwa [log_g]

def slow : Band where
  v := w
  one := one_le_w
  mono := w_mono
  mild := w_mild (by norm_num)
  covers := .of_forall fun _ => le_rfl

lemma dominate_all (b c : Band) (h : ∀ᶠ k in atTop, b.v k ≤ c.v k) :
    ∃ a : ℝ≥0, ∀ k, b.v k ≤ c.v k * a := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  refine ⟨b.v k, fun i => ?_⟩
  rcases le_total i k with e | e
  · exact (b.mono e).trans (le_mul_of_one_le_left' (c.one i))
  · exact (hk i e).trans (le_mul_of_one_le_right' (b.one k))

lemma Band.slow_le (b : Band) : ∃ a : ℝ≥0, ∀ k, w k ≤ b.v k * a :=
  dominate_all slow b b.covers

end OAI.NumberTheory.Langlands.BlochKato.TP.Amp
