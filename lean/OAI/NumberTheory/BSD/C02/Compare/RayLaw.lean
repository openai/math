module

public import OAI.NumberTheory.HeckeWeil.AR.CallLaw
public import OAI.NumberTheory.HeckeWeil.AR.Solar
import OAI.NumberTheory.HeckeWeil.AR.Displ
import OAI.NumberTheory.HeckeWeil.AR.Flow

/-!
# Dilation and clipping estimates from the ray law
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C02

open MeasureTheory HeckeWeil.AR Filter Topology
attribute [local instance] displAPI

variable {X : Type*} [BT X] {p : ℝ → X} {t : ℝ}

public theorem displ_one_to_zero (hp : IsRay p) (hp0 : p 0 = 0) (ht : 0 ≤ t) :
    displ (p t) 0 = (displ (p 1) 0).map (t * ·) := by
  let T := max t 1
  have h0 {s : ℝ} (hs : 0 ≤ s) (hT : s ≤ T) :
      displ 0 (p s) = (displ 0 (p T)).map (s / T * ·) := by
    rw [← hp.chord_fraction hs hT, hp0, displ_chord, fraction_eq hs hT]
  rw [← displ_rev 0 (p t), ← displ_rev 0 (p 1), h0 ht (le_max_left ..),
      h0 zero_le_one (le_max_right ..)]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext z
  simp only [Function.comp_apply]
  ring


variable {μ : Measure ℝ}

private theorem dist_tails (M : ℝ) (x : X) (ht : 0 ≤ t)
    (hlaw : displ x 0 = μ.map (t * ·)) :
    dist x (x ⊓ anchor (M*t)) ^ 2 = t^2 * ∫ z, min 0 (z + M) ^ 2 ∂μ ∧
    dist x (x ⊔ anchor (-(M*t))) ^ 2 = t^2 * ∫ z, max 0 (z - M) ^ 2 ∂μ := by
  have lo := @displ_inf X inferInstance inferInstance x (shift (0:X) (M*t)) 0
  have hi := @displ_sup X inferInstance inferInstance x (shift (0:X) (-(M*t))) 0
  rw [shift_zero, inf_comm] at lo
  rw [shift_zero, sup_comm] at hi
  constructor
  · rw [← displ_second (bt_tight _) (bt_tight _), anchor, lo, displ_shift_right,
      hlaw, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [Function.comp_apply, ← mul_pow]
    rw [mul_min_of_nonneg _ _ ht, mul_zero, mul_add, mul_comm M t]
  · rw [← displ_second (bt_tight _) (bt_tight _), anchor, hi, displ_shift_right,
      hlaw, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [Function.comp_apply, ← mul_pow]
    rw [mul_max_of_nonneg _ _ ht, mul_zero, mul_sub, sub_eq_add_neg, mul_comm M t]

universe u

/-- Uniform clipping on a family sharing the unit law. -/
public theorem ray_clip_uniform (μ : Measure ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ {X : Type u} [BT X] {p : ℝ → X},
      IsRay p → p 0 = 0 → displ (p 1) 0 = μ → ∀ {t : ℝ}, 0 < t →
      dist (p t) (clip (p t) (-(M * t)) (M * t)) ≤ ε * t := by
  by_cases hμ : Integrable (fun z => z^2) μ
  swap
  · refine ⟨1, one_pos, fun {_ _ p} _ _ he => (hμ ?_).elim⟩
    rw [← he]
    exact displ_sq ..
  have lo : Tendsto (fun M => ∫ z, min 0 (z + M) ^ 2 ∂μ) atTop (𝓝 0) := by
    rw [show 𝓝 (0:ℝ) = 𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun M => by fun_prop) ?_ hμ (.of_forall fun z => ?_)
    · filter_upwards [eventually_ge_atTop 0] with M hM
      apply Eventually.of_forall
      intro z
      rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_sq, abs_of_nonpos (min_le_left ..)]
      rw [neg_le]
      exact le_min (by simp) ((neg_abs_le z).trans (le_add_of_nonneg_right hM))
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (-z)] with M hM
      rw [min_eq_left (by linarith : 0 ≤ z + M)]
      simp
  have hi : Tendsto (fun M => ∫ z, max 0 (z - M) ^ 2 ∂μ) atTop (𝓝 0) := by
    rw [show 𝓝 (0:ℝ) = 𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun M => by fun_prop) ?_ hμ (.of_forall fun z => ?_)
    · filter_upwards [eventually_ge_atTop 0] with M hM
      apply Eventually.of_forall
      intro z
      rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_sq, abs_of_nonneg (le_max_left ..)]
      exact max_le (abs_nonneg _) ((sub_le_self _ hM).trans (le_abs_self _))
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop z] with M hM
      rw [max_eq_left (sub_nonpos.mpr hM)]
      simp
  have he : 0 < (ε/2)^2 := by positivity
  obtain ⟨M, hM, hli, hhi⟩ :=
    ((eventually_gt_atTop 0).and ((lo.eventually_le_const he).and (hi.eventually_le_const he))).exists
  refine ⟨M, hM, ?_⟩
  intro X _ p hp hp0 hone t ht
  have h := displ_one_to_zero hp hp0 ht.le
  rw [hone] at h
  obtain ⟨hx, hy⟩ := dist_tails M (p t) ht.le h
  have hx' := hx.le.trans (mul_le_mul_of_nonneg_left hli (sq_nonneg t))
  have hy' := hy.le.trans (mul_le_mul_of_nonneg_left hhi (sq_nonneg t))
  rw [← mul_pow, sq_le_sq₀ dist_nonneg (by positivity)] at hx' hy'
  rw [clip]
  refine (dist_triangle _ _ _).trans ((add_le_add hy'
    ((dist_sup_right_le ..).trans hx')).trans ?_)
  exact le_of_eq (by ring)

public theorem ray_size (hp : IsRay p) (hp0 : p 0 = 0) (hone : displ (p 1) 0 = μ)
    (ht : 0 ≤ t) :
    size (p t) = t * Real.sqrt (∫ z, z^2 ∂μ) := by
  rw [← hone, displ_second (bt_tight _) (bt_tight _), Real.sqrt_sq dist_nonneg,
    size, ← hp0, hp ht le_rfl, sub_zero, abs_of_nonneg ht, dist_comm]

public theorem ray_len (hp : IsRay p) (hp0 : p 0 = 0) (hone : displ (p 1) 0 = μ)
    (ht : 0 ≤ t) :
    len (p t) = -(t * ∫ z, z ∂μ) := by
  have hm := @displ_mean X inferInstance inferInstance (p t) 0
  rw [displ_one_to_zero hp hp0 ht, hone, integral_map (by fun_prop) (by fun_prop),
    integral_const_mul, len_zero, zero_sub] at hm
  rw [hm, neg_neg]

end OAI.NumberTheory.BSD.C02
