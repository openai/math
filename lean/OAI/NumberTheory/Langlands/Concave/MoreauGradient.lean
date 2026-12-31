module

public import OAI.NumberTheory.Langlands.Concave.MoreauSlope
public import OAI.NumberTheory.Langlands.CAT0DirectionalDifferential
import OAI.NumberTheory.Langlands.CAT0Gradients
import OAI.NumberTheory.Langlands.CAT0FirstVariation
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Envelope gradient and maximal ascent
-/

public section

noncomputable section
open Set Filter Topology
namespace OAI.NumberTheory.Langlands.Concave

open Langlands

variable {X : Type*} [MetricSpace X]

/-- Gradient of the envelope. -/
@[expose] def proxVelocity (f : Concave X) (t : ℝ) (x : X) : CATangent x :=
  dilate t⁻¹ (geoLog x (f.prox t x))

/-- Maximal ascent vector at a regular point. -/
@[expose] def ascent (f : Concave X) (x : X) : CATangent x :=
  limUnder (𝓝[>] 0) (fun t => f.proxVelocity t x)

variable [CAT0 X] (f : Concave X) {s t : ℝ}

lemma proxVelocity_speed (ht : 0 < t) (x : X) :
    dist (f.proxVelocity t x) 0 = dist x (f.prox t x) / t := by
  rw [proxVelocity, dist_dilate_zero _ (inv_pos.mpr ht).le, dist_geoLog_zero, div_eq_inv_mul]

variable [CompleteSpace X]

lemma geoDiffAt_M (ht : 0 < t) (x : X) : GeoDiffAt (f.M t) x :=
  (f.geoConcaveOn_M ht).geoDiffAt univ_mem (f.locallyLipschitz_M ht x)

lemma M_velocity_support (ht : 0 < t) (x y : X) :
    f.M t y - f.M t x ≤ pairing (f.proxVelocity t x) (geoLog x y) := by
  apply (f.M_support ht ht x y).trans
  rw [proxVelocity, pairing_dilate _ _ (inv_pos.mpr ht).le, sub_self, zero_mul,
    zero_div, add_zero, dist_comm y]
  field_simp
  linear_combination geoLog_hinge x (f.prox t x) y

lemma M_variation (ht : 0 < t) (x y : X) :
    Tendsto (fun s ↦ (f.M t (interp x y s) - f.M t x) / s)
      (𝓝[>] 0) (𝓝 (pairing (f.proxVelocity t x) (geoLog x y))) := by
  have hl := (first_variation x y (f.prox t x)).neg.const_mul t⁻¹
  rw [neg_neg, pairing_comm, ← pairing_dilate _ _ (inv_pos.mpr ht).le] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [CATangent.eventually_pos] with s hs
    refine le_trans ?_ (div_le_div_of_nonneg_right (f.M_lower ht ht x _) hs.le)
    exact le_of_eq (by ring)
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
    refine (div_le_iff₀ hs.1).mpr ((f.M_velocity_support ht x _).trans ?_)
    rw [geoLog_interp _ _ hs.1.le hs.2, pairing_dilate_right _ _ hs.1.le, mul_comm]

lemma geoDiff_M (ht : 0 < t) (x : X) (v : CATangent x) :
    geoDiff (f.M t) x v = pairing (f.proxVelocity t x) v :=
  (f.geoDiffAt_M ht x).eq_pairing _ (f.M_variation ht x) v

lemma geoGradient_M (ht : 0 < t) (x : X) :
    geoGradient (f.M t) x = f.proxVelocity t x :=
  (IsGeoGradient.of_eq (f.geoDiff_M ht x)).eq.symm

lemma dist_proxVelocity (hs : 0 < s) (hst : s ≤ t) (x : X) :
    dist (f.proxVelocity s x) (f.proxVelocity t x) ^ 2 ≤
      (dist x (f.prox s x) / s)^2 - (dist x (f.prox t x) / t)^2 := by
  have ht := hs.trans_le hst
  have h₁ := pow_le_pow_left₀ dist_nonneg (f.dist_prox_time hs hst x) 2
  have h₂ := pow_le_pow_left₀ (div_nonneg dist_nonneg ht.le) (f.speed_anti hs hst x) 2
  have h₃ := geoLog_hinge x (f.prox s x) (f.prox t x)
  rw [proxVelocity, proxVelocity, dist_dilate_sq _ _ (inv_pos.mpr hs).le (inv_pos.mpr ht).le,
    dist_geoLog_zero, dist_geoLog_zero]
  field_simp at h₁ h₂ ⊢
  apply (mul_le_mul_iff_right₀ ht).mp
  linear_combination s*h₁ + s*h₂ + s*t^2*h₃

variable {f} {x : X}

lemma Regular.tendsto_velocity (h : f.Regular x) :
    Tendsto (fun t ↦ f.proxVelocity t x) (𝓝[>] 0) (𝓝 (f.ascent x)) := by
  refine Cauchy.le_nhds_lim (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩)
  have hlt : f.ascSlope x ^ 2 - (ε/2)^2 < f.ascSlope x ^ 2 :=
    sub_lt_self _ (pow_pos (half_pos hε) _)
  obtain ⟨t, ht, ht'⟩ := (CATangent.eventually_pos.and
    ((h.tendsto_speed.pow 2).eventually (lt_mem_nhds hlt))).exists
  refine ⟨Metric.ball (f.proxVelocity t x) (ε/2), ?_,
    fun p hp q hq ↦ (dist_triangle_right p q _).trans_lt
      ((add_lt_add (Metric.mem_ball.mp hp) (Metric.mem_ball.mp hq)).trans_eq (add_halves _))⟩
  refine mem_map.mpr (mem_of_superset (Ioc_mem_nhdsGT ht) fun s hs ↦ ?_)
  have hsq := pow_le_pow_left₀ (div_nonneg dist_nonneg hs.1.le)
    (h.slopeLe.speed_le hs.1) 2
  refine Metric.mem_ball.mpr (lt_of_pow_lt_pow_left₀ 2 (half_pos hε).le ?_)
  linear_combination f.dist_proxVelocity hs.1 hs.2 x + hsq + ht'

lemma Regular.ascent_speed (h : f.Regular x) : dist (f.ascent x) 0 = f.ascSlope x := by
  refine tendsto_nhds_unique (h.tendsto_velocity.dist tendsto_const_nhds) (h.tendsto_speed.congr' ?_)
  filter_upwards [CATangent.eventually_pos] with t ht
  rw [proxVelocity_speed _ ht]

lemma Regular.ascent_support (h : f.Regular x) {y : X} (hy : y ∈ f.dom) :
    f y - f x ≤ pairing (f.ascent x) (geoLog x y) := by
  refine le_of_tendsto_of_tendsto ((f.tendsto_M_zero hy).sub (f.tendsto_M_zero h.mem))
    (h.tendsto_velocity.pairing tendsto_const_nhds) ?_
  filter_upwards [CATangent.eventually_pos] with t ht using f.M_velocity_support ht x y

lemma Regular.ascent_minimal (h : f.Regular x) (v : CATangent x)
    (hv : ∀ y ∈ f.dom, f y - f x ≤ pairing v (geoLog x y)) :
    f.ascSlope x ^ 2 ≤ pairing v (f.ascent x) := by
  refine le_of_tendsto_of_tendsto h.tendsto_val_rise
    (tendsto_const_nhds.pairing h.tendsto_velocity) ?_
  filter_upwards [CATangent.eventually_pos] with t ht
  dsimp [proxVelocity]
  rw [pairing_dilate_right _ _ (inv_pos.mpr ht).le, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hv _ (f.prox_mem ht x)) (inv_pos.mpr ht).le

lemma gradient_ascent (hx : f.dom ∈ 𝓝 x) (hl : LipschitzNear f x) :
    f.Regular x ∧ geoGradient f x = f.ascent x := by
  have hg := f.concave.gradient hx hl
  have hsup {y} (hy : y ∈ f.dom) := hg.chord_bound f.concave (mem_of_mem_nhds hx) hl hy
  have hr : f.Regular x := by
    refine ⟨dist (geoGradient f x) 0, mem_of_mem_nhds hx, dist_nonneg, fun y hy ↦ ?_⟩
    rw [← dist_geoLog_zero x y]
    exact (hsup hy).trans ((le_abs_self _).trans (abs_pairing_le ..))
  have hle : dist (geoGradient f x) 0 ≤ f.ascSlope x :=
    hg.slope_le hl hr.slopeLe.nonneg ((eventually_mem_set.mpr hx).mono fun y hy ↦ by
      rw [dist_comm]
      exact hr.slopeLe.le hy)
  refine ⟨hr, dist_le_zero.mp (le_of_sq_le_sq ?_ le_rfl)⟩
  rw [dist_sq_eq, hr.ascent_speed]
  linear_combination pow_le_pow_left₀ dist_nonneg hle 2 + 2*hr.ascent_minimal _ (fun _ => hsup)

end OAI.NumberTheory.Langlands.Concave
