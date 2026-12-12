module

public import OAI.NumberTheory.EffectiveVojta.Jacobian.TargetLabel
import OAI.NumberTheory.Vojta.Geometry.Boundary.ChartBounds
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Gain at infinity

The product formula for the common divisor of the Jacobian powers
gives a strict weighted degree inequality if the volume estimate fails.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open OAI.NumberTheory.Transcendence.Arith Gauge
open Real (log)

open OAI.NumberTheory.Vojta.Geometry.Boundary (logv hasMean_logv light_choice logv_intCast)

private lemma finite_le {a b : ℤ} (ha : a ≠ 0) (hb : b ∣ a) (v : FinPlace ℚ) :
    logv (.fin v) a ≤ logv (.fin v) b := by
  let w := Place.fin v
  refine Real.log_le_log (w.abv.pos (Int.cast_ne_zero.mpr ha)) ?_
  obtain ⟨c, rfl⟩ := hb
  rw [Int.cast_mul, map_mul]
  exact mul_le_of_le_one_right (w.abv.nonneg _)
    ((w.isNonarchimedean (Place.not_isInf_fin _)).apply_intCast_le_one
      (map_zero_le w.abv 1) (map_one w.abv) (map_neg_eq_map w.abv))

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

variable (C) in
/-- Mean appearing in the statement. -/
@[expose] public def score (x : I → ℤ) (y : A → I → ℤ) (c : Place ℚ → A) : ℝ :=
  mean (fun v =>
    log (v.abv (C.jac x (c v))) - arch v (∑ i, log |(y (c v) i : ℝ)|))

variable {n H : ℝ} {u : LabelData I A}

private theorem compare (t : C.Target H u)
    (c : Place ℚ → A) (hc : ∀ v, c (.inf v) = C.star) :
    C.T * C.score u.x u.y c ≤
      log (C.j u.x C.star) - log (C.linear u) - C.T * ∑ i, log (u.y C.star i) := by
  let L (a : A) := ∑ i, log (u.y a i)
  let f (a : A) (v : Place ℚ) := logv v (C.jac u.x a) - arch v (L a)
  have hf : HasMean (fun v => f (c v) v) (C.score u.x u.y c) := by
    unfold score
    simp_rw [Real.log_abs]
    exact (light_choice c (f := f)
      (fun a => (hasMean_logv _).light.sub (light_arch _))).hasMean
  let r := log (C.j u.x C.star) - log (C.linear u) - C.T * L C.star
  refine le_trans ((hf.const_mul _).le ((hasMean_logv (C.linear u)).add (hasMean_arch r)) ?_)
    (zero_add r).le
  intro v
  have hj a : logv v (C.j u.x a) = C.T * logv v (C.jac u.x a) := by
    rw [logv, Frame.j, Int.cast_pow, map_pow, Real.log_pow, logv]
  unfold f
  rw [mul_sub, ← hj]
  cases v with
  | inf v =>
    rw [hc, arch_eq (Place.isInf_inf _), arch_eq (Place.isInf_inf _),
      logv_intCast, logv_intCast, Real.log_abs, Real.log_abs]
    unfold r
    exact le_of_eq (by abel)
  | fin v =>
    rw [arch_eq_zero (Place.not_isInf_fin _), mul_zero, sub_zero,
      arch_eq_zero (Place.not_isInf_fin _), add_zero]
    exact finite_le (t.j_ne _) (t.dvd _) v

private lemma log_short {z : ℤ} (hH : 0 < H) (hz : Short H z) : log z / H ≤ 1 := by
  rw [div_le_one hH]
  by_cases h : (z : ℝ) = 0
  · rw [h, Real.log_zero]; exact hH.le
  · rw [← Real.log_abs, Real.log_le_iff_le_exp (abs_pos.mpr h)]
    exact hz.abs_le

local notation "M" => (C.m : ℝ)
local notation "δ" => (1 / n ^ 6)
local notation "K" => (M ^ 20)

/-- Failure of the volume estimate at the target implies the strict
weighted degree inequality in `DegreeBounds`. -/
public theorem degreeBounds_of_gain (h : C.Bounds n H) (t : C.Target H u)
    (c : Place ℚ → A) (hc : ∀ v, c (.inf v) = C.star)
    (gt : H / n < C.score u.x u.y c) :
    C.DegreeBounds n δ K (fun i => log (C.label u i) / H) := by
  have hH := zero_lt_one.trans_le h.one
  have hw : log (C.label u .w) / H = 0 := by simp [label, t.w]
  refine ⟨fun _ => div_nonneg (Real.log_intCast_nonneg _) hH.le,
    fun i => log_short hH (t.sx i), fun i => log_short hH (t.sy _ i),
    hw.trans_le zero_le_one, ?_, ?_, ?_⟩
  · rw [h.scale]
    scl only [h.n0, h.n_le, h.ci]
  · rw [weightedDegreeCost, homogenizingExponent, h.scale]
    scl only [h.n0, h.n_le, h.ci]
  let Y := ∑ i, log (u.y C.star i) / H
  have hy : Y ≤ n :=
    (Finset.sum_le_card_nsmul _ _ _ (fun i _ => log_short hH (t.sy _ i))).trans
      (by simpa using h.ci)
  have gain : C.T / n ≤ log (C.label u .d) / H - log (C.label u .r) / H - C.T * Y := by
    unfold Y
    rw [← Finset.sum_div, ← sub_div, ← mul_div_assoc, ← sub_div, le_div_iff₀ hH,
      label, label, Int.cast_mul, Int.cast_mul,
      Real.log_mul (Int.cast_ne_zero.mpr (t.j_ne _)) (Int.cast_ne_zero.mpr t.twist_ne),
      Real.log_mul (Int.cast_ne_zero.mpr t.linear_ne) (Int.cast_ne_zero.mpr t.twist_ne),
      add_sub_add_right_eq_sub, div_mul_eq_mul_div, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left gt.le (Nat.cast_nonneg _)).trans (compare t c hc)
  have error : (δ + δ * n) * C.T + (M + 1) * (n + 1) + 1 / K ≤ C.T / n := by
    rw [h.scale]
    scl only [h.n0, h.long]
  change _ + weightedDegreeCost I n δ C.m C.T Y _ ≤ _
  beta_reduce
  rw [hw, weightedDegreeCost, mul_zero, add_zero]
  have hn : 0 < n := by linarith only [h.n0]
  linear_combination gain + error + δ * (C.T : ℝ) * hy

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
