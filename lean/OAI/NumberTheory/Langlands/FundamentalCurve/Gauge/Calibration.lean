module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.GaugeIneq
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Window scale via calibration

Proves covariance of finite window lengths (as in P2 fc:orb:windows)
for a pair of evaluated realizations of the horizontal category with

* identical slope at 0 (same point),
* availability of common calibrators for every narrow duration interval,
  rescaled by a constant on one side.

Simplification: replace the exact averaging identity for the slope of the probe
(`fc:orb:derivative`) by inequalities (`GaugeIneq`) + powering.
-/

open Filter
open scoped Topology

public theorem OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.amplify_pair {A : Type} (f g : A → ℝ) (pair : A → A → A)
    (hf : ∀ a b, f (pair a b) = f a * f b)
    (hg : ∀ a b, g (pair a b) = g a * g b)
    {r s : ℝ} (hr : 0 < r) (le : ∀ a, f a * r ≤ g a * s)
    (a : A) (h : 0 ≤ g a) : f a ≤ g a := by
  by_contra! ha
  have hp := h.trans_lt ha
  have pow (n : ℕ) (hn : 0 < n) : ∃ b, f b = f a ^ n ∧ g b = g a ^ n := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨a, (pow_one _).symm, (pow_one _).symm⟩
    | succ k _ ih =>
      obtain ⟨b, fb, gb⟩ := ih
      exact ⟨pair b a, by rw [hf, fb, pow_succ], by rw [hg, gb, pow_succ]⟩
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg h hp.le)
    ((div_lt_one hp).mpr ha)).mul_const s
  rw [zero_mul] at ht
  refine hr.not_ge (ge_of_tendsto ht ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨b, fb, gb⟩ := pow n hn
  change r ≤ _
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀' (pow_pos hp n), ← fb, ← gb]
  exact le b

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gauge

open ArithmeticIntersections Arith Set
open scoped Ac

variable {R S S' : Arith} [SlopeTensor S] [SlopeTensor S']
  {i : TMap R S} {i' : TMap R S'} {v : S.Place} {v' : S'.Place}
  {e : v.Eval} {e' : v'.Eval}
  (hi : ∀ A, S.rank (i.g A) = R.rank A)
  (hi' : ∀ A, S'.rank (i'.g A) = R.rank A)
  (h : ∀ X, e'.slope (i'.c X) 0 = e.slope (i.c X) 0)

include hi hi' h

theorem slope_compare {g : Gauge R} {s t s' t' u' : ℝ}
    (hb : g.Between i e s t) (hb' : g.Between i' e' s' t')
    (hs : 0 ≤ s) (ht' : 0 ≤ t') (hu' : t' < u') (X : R.C) :
    e'.slope (i'.c X) u' ≤ e.slope (i.c X) s := by
  refine amplify_pair (fun Y => e'.slope (i'.c Y) u') (fun Y => e.slope (i.c Y) s)
    (· ⊗ₒ ·) (fun _ _ => eval_slope_tensor ..) (fun _ _ => eval_slope_tensor ..)
    (s := u') (sub_pos.mpr hu') ?_ X (e.slope_nonneg ..)
  intro Y
  apply le_of_mul_le_mul_left _ g.pos
  rw [← mul_assoc, ← mul_assoc _ _ u']
  refine (hb'.le_probe hi' Y ht' hu'.le).trans ?_
  rw [h]
  exact mul_le_mul_of_nonneg_right (hb.probe_le hi Y hs) (ht'.trans hu'.le)

variable {c : ℝ} (hc : 0 < c)
    (avail : ∀ ⦃s t : ℝ⦄, 0 < s → s < t →
      ∃ g : Gauge R, g.Between i e s t ∧ g.Between i' e' (c * s) (c * t))

include hc avail

theorem slope_scale (X : R.C) {s : ℝ} (hs : 0 < s) :
    e'.slope (i'.c X) (c * s) = e.slope (i.c X) s := by
  apply le_antisymm
  · refine le_of_tendsto (e'.slope_right _ _) ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : c * s < u)
    obtain ⟨t, hst, htu⟩ := exists_between ((lt_div_iff₀' hc).mpr hu)
    obtain ⟨g, hg, hg'⟩ := avail hs hst
    exact slope_compare hi hi' h hg hg' hs.le (mul_pos hc (hs.trans hst)).le
      ((lt_div_iff₀' hc).mp htu) X
  · refine le_of_tendsto (e.slope_right _ _) ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : s < u)
    obtain ⟨t, hst, htu⟩ := exists_between hu
    obtain ⟨g, hg, hg'⟩ := avail hs hst
    exact slope_compare hi' hi (fun Y => (h Y).symm) hg' hg (mul_pos hc hs).le
      (hs.trans hst).le htu X

theorem trace_scale (X : R.C) (s : ℝ) :
    e'.trace (i'.c X) (c * s) = c * e.trace (i.c X) s := by
  rcases le_total s 0 with hs | hs
  · rw [e'.trace_of_nonpos _ (mul_nonpos_of_nonneg_of_nonpos hc.le hs),
      e.trace_of_nonpos _ hs, mul_zero]
  rw [← e'.integral_slope, ← e.integral_slope,
    ← intervalIntegral.integral_of_le (mul_nonneg hc.le hs),
    ← intervalIntegral.integral_of_le hs]
  nth_rw 1 [← mul_zero c]
  rw [← intervalIntegral.smul_integral_comp_mul_left, smul_eq_mul]
  congr 1
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le hs]
  exact fun _ hu => slope_scale hi hi' h hc avail X hu.1

end OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
