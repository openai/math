module

public import Mathlib.Analysis.Complex.Exponential
public import OAI.NumberTheory.Vojta.Geometry.JetCounting.TypicalMonomials
import all OAI.NumberTheory.Vojta.Geometry.JetCounting.SimplexConcentration
import all OAI.NumberTheory.Vojta.Geometry.JetCounting.DimensionEstimate
import Mathlib.NumberTheory.Harmonic.Bounds
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# An explicit length threshold for the positive-slot argument

We make the parameter choices in the slot-counting argument explicit.
For complexity B (generator and path count/length, move cost,
dimension), choose K ≥ exp(B⁸) and aim at error 1/K.
A length parameter m ≥ exp(K²⁰) suffices.

A logarithmic lower bound on the harmonic sum gives concentration
even after weighting deviations exponentially.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count Real

lemma odd_lower (m : ℕ) : log m ≤ 2 * oddH m := by
  refine (log_le_harmonic_floor m (Nat.cast_nonneg _)).trans ?_
  rw [Nat.floor_natCast, oddH, Fin.sum_univ_eq_sum_range (fun j => 1 / (2 * (j : ℝ) + 1)),
    Finset.mul_sum, harmonic]
  push_cast
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← one_div, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma odd_upper (m : ℕ) : oddH m ≤ m := by
  calc
    _ ≤ ∑ _i : Fin m, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ =>
        (div_le_one (by positivity)).mpr (by simp)
    _ = _ := by simp

variable {I : Type} [Fintype I] {m p L : ℕ} {B H K : ℝ}

lemma reserve_le (hB : 10 ≤ B) (hL : L ≤ B) :
    reserve L ≤ exp (B ^ 8) := by
  scl unfold [reserve] only [hB, hL]

lemma moment_le (hB : 10 ≤ B) (hi : Fintype.card I ≤ B) :
    bound I ≤ exp (B ^ 8) := by
  scl unfold [bound] only [hB, hi]

-- Control the gap after inflating dimensions by exp(b τ).
lemma gap {b R M : ℝ} (hK : 10 ≤ K)
    (hb : 0 ≤ b) (hb' : b ≤ K ^ 4)
    (hR : 0 ≤ R) (hR' : R ≤ K) (hM : 0 ≤ M) (hM' : M ≤ K) :
    let τ := 1 / K ^ 8
    let a := R * exp (b * τ)
    let c := R + 1
    (a + c) * τ * (M + 1) ≤ c - a := by
  intro τ a c
  have habs : |b * τ| ≤ 1 / K ^ 4 := by scl unfold [τ] only [hK, hb, hb']
  have hsmall : |b * τ| ≤ 1 := habs.trans (by scl only [hK])
  have hg : a - R ≤ 1 / 2 := by
    calc
      _ = R * (exp (b * τ) - 1) := by rw [mul_sub, mul_one]
      _ ≤ R * (2 * |b * τ|) := mul_le_mul_of_nonneg_left
        ((abs_le.mp (abs_exp_sub_one_le hsmall)).2) hR
      _ ≤ 1 / 2 := by scl only [hK, habs, hR, hR']
  have ha : 0 ≤ a := mul_nonneg hR (exp_pos _).le
  refine le_trans (b := (1 / 2 : ℝ)) ?_ (by dsimp [c]; linarith only [hg])
  scl unfold [τ, c] only [hK, hg, ha, hR, hR', hM, hM']

lemma concentrate {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hK : 10 ≤ K)
    (hb : b ≤ K ^ 4)
    (hgap : (a + c) * (1 / K ^ 8) * (bound I + 1) ≤ c - a)
    (hm : exp (K ^ 20) ≤ m) (hp : 0 < p) :
    Concentrated I m p ((m : ℝ) ^ 3 * (p : ℝ) ^ m) b (1 / K ^ 8) a c := by
  have hK0 : 0 < K := by linarith only [hK]
  have hm0 : 0 < (m : ℝ) := lt_of_lt_of_le (exp_pos _) hm
  have ho := ((le_log_iff_exp_le hm0).mpr hm).trans (odd_lower m)
  have ho0 : 0 < oddH m := by linarith only [ho, pow_pos hK0 20]
  have hd : 0 < (m : ℝ) ^ 3 * (p : ℝ) ^ m := by positivity
  refine concentrated_of_rate ha hc (by positivity) (by scl only [hK]) hgap hp
    (div_pos ho0 hd) hd ?_ (div_mul_cancel₀ _ hd.ne') ?_ ?_
  · field_simp
    exact odd_upper m
  · exact hb.trans (by scl only [hK, ho])
  · scl only [hK, ho]

-- See LongJets'.weaken in Stronger.
lemma weaken {D δ : ℝ} (h : AtScale' I m p D L H δ) : AtScale I m p D L H δ := by
  intro k _ R _ _ _ S hS A _ hA
  exact h k S hS S subset_rfl (by
    refine ⟨1, by omega, fun n => ?_⟩
    rw [one_mul, Nat.succ_mul]
    exact Nat.le_add_left _ _) hA

/-- The positive-slot statement with an explicit threshold. -/
public theorem atScale_explicit (hB : 10 ≤ B)
    (hi : Fintype.card I ≤ B) (hL : L ≤ B) (hh : 0 ≤ H) (hH : H ≤ B)
    (hBK : exp (B ^ 8) ≤ K)
    (hm : exp (K ^ 20) ≤ m) (hp : 0 < p) :
    AtScale I m p ((m : ℝ) ^ 3 * (p : ℝ) ^ m) L H (1 / K) := by
  have hBK' : B ≤ K := by scl only [hB, hBK]
  have hK := hB.trans hBK'
  have hK0 : 0 < K := by linarith only [hK]
  let τ := 1 / K ^ 8
  let α := 1 / K ^ 2
  let b := L * H / α
  have hτ : 0 < τ := by unfold τ; positivity
  have hα : 0 < α := by unfold α; positivity
  have hb : b ≤ K ^ 4 := by scl unfold [b, α] only [hK, hBK', hL, hh, hH]
  have hm0 : 0 < (m : ℝ) := lt_of_lt_of_le (exp_pos _) hm
  apply weaken
  refine atScale (b := b) (by positivity) hτ hh hα ?_ ?_ rfl ?_
  · scl unfold [τ] only [hK]
  · scl unfold [α] only [hK, hL, hBK']
  exact concentrate (by positivity) (by positivity) hK hb
    (gap hK (by unfold b; positivity) hb
      (Nat.cast_nonneg _) ((reserve_le hB hL).trans hBK)
      (by unfold bound; positivity) ((moment_le hB hi).trans hBK))
    hm hp

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
