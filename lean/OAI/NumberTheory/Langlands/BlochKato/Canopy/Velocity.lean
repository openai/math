module

public import OAI.NumberTheory.Langlands.BlochKato.Canopy.Global
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# L² velocity and Dirichlet paths
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Canopy
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

abbrev ray := volume.restrict (Ioi (0 : ℝ))

abbrev Velocity (F : Type*) [NormedAddCommGroup F] := Lp F 2 ray

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def path (v : Velocity F) (s : ℝ) : F := ∫ x in (0:ℝ)..s, (Ioi 0).indicator v x

variable (v : Velocity F)

omit [InnerProductSpace ℝ F] in
private lemma loc : LocallyIntegrable ((Ioi 0).indicator v) volume :=
  ((memLp_indicator_iff_restrict measurableSet_Ioi).2 (Lp.memLp v)).locallyIntegrable
    (by norm_num)

omit [InnerProductSpace ℝ F] in
private lemma ii (s t : ℝ) : IntervalIntegrable ((Ioi 0).indicator v) volume s t :=
  (intervalIntegrable_iff').2 ((loc v).integrableOn_isCompact isCompact_uIcc)

lemma path_zero : path v 0 = 0 := by simp [path]

lemma path_sub {s t : ℝ} (h : s ≤ t) :
    path v t - path v s = ∫ x in Ioc s t, v x ∂ray := by
  rw [path, path, intervalIntegral.integral_interval_sub_left (ii ..) (ii ..),
    intervalIntegral.integral_of_le h, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_comm]
  simp only [ray, Measure.restrict_restrict measurableSet_Ioc]

lemma path_eq (s : ℝ) : path v s = ∫ x in Ioc 0 s, v x ∂ray := by
  rcases le_total 0 s with hs | hs
  · simpa only [path_zero, sub_zero] using path_sub v hs
  have hp := path_sub v hs
  have hz : Ioc s 0 ∩ Ioi 0 = ∅ := eq_empty_iff_forall_notMem.2
    (fun _ hx => not_lt_of_ge hx.1.2 hx.2)
  simpa [path_zero, ray, Measure.restrict_restrict measurableSet_Ioc, hz,
    Ioc_eq_empty_of_le hs] using hp

lemma path_deriv [CompleteSpace F] : ∀ᵐ s ∂ray, HasDerivAt (path v) (v s) s := by
  apply (ae_restrict_iff' measurableSet_Ioi).2
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral (loc v)] with s hs hs'
  unfold path
  simpa only [indicator_of_mem hs'] using hs 0

private lemma dist_path_le (s t : ℝ) :
    dist (path v s) (path v t) ≤
      dist (∫ x in 0..s, ‖(Ioi 0).indicator v x‖) (∫ x in 0..t, ‖(Ioi 0).indicator v x‖) := by
  rw [dist_eq_norm, Real.dist_eq, path, path,
    intervalIntegral.integral_interval_sub_left (ii ..) (ii ..),
    intervalIntegral.integral_interval_sub_left (ii ..).norm (ii ..).norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

lemma path_ac (a : ℝ) : AbsolutelyContinuousOnInterval (path v) 0 a := by
  have h := (ii v 0 a).norm.absolutelyContinuousOnInterval_intervalIntegral
    left_mem_uIcc
  rw [absolutelyContinuousOnInterval_iff] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := h ε hε
  exact ⟨δ, hδ, fun E hE hlen =>
    (Finset.sum_le_sum (fun _ _ => dist_path_le v _ _)).trans_lt (h E hE hlen)⟩

omit [InnerProductSpace ℝ F] in
lemma integrable_sq_velocity : Integrable (fun s => ‖v s‖ ^ 2) ray :=
  (Lp.memLp v).norm.integrable_sq

lemma integral_sq_velocity :
    (∫ s, ‖v s‖ ^ 2 ∂ray) = ‖v‖ ^ 2 := by
  simpa only [L2.inner_def, real_inner_self_eq_norm_sq] using real_inner_self_eq_norm_sq v

private lemma has_energy_core {u : ℝ → F}
    (hac : ∀ a : ℝ, 0 ≤ a → AbsolutelyContinuousOnInterval u 0 a)
    (h : ∀ᵐ s ∂ray, HasDerivAt u (v s) s) :
    FiniteEnergy u ∧ energy u = ‖v‖ ^ 2 := by
  have hsq : (fun s => ‖deriv u s‖ ^ 2) =ᵐ[ray] fun s => ‖v s‖ ^ 2 := h.mono fun s hs => by
    simp only [hs.deriv]
  exact ⟨⟨hac, h.mono fun _ hs => hs.differentiableAt, (integrable_sq_velocity v).congr hsq.symm⟩,
    (integral_congr_ae hsq).trans (integral_sq_velocity v)⟩

lemma energy_path [CompleteSpace F] : FiniteEnergy (path v) ∧ energy (path v) = ‖v‖ ^ 2 :=
  has_energy_core v (fun a _ => path_ac v a) (path_deriv v)

variable {u : ℝ → F}

private lemma velocity_of_finite (h : FiniteEnergy u) :
    ∃ v : Velocity F, ∀ᵐ s ∂ray, HasDerivAt u (v s) s := by
  have hc : ContinuousOn u (Ioi 0) := by
    intro x hx
    obtain ⟨a, ha⟩ := exists_gt x
    change 0 < x at hx
    have ha' := (hx.trans ha).le
    have hn : uIcc 0 a ∈ 𝓝 x := by rw [uIcc_of_le ha']; exact Icc_mem_nhds hx ha
    exact ((h.ac a ha').continuousOn.continuousAt hn).continuousWithinAt
  obtain ⟨d, -, dpos, dlim0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have dlim : Tendsto d atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨dlim0, .of_forall dpos⟩
  have hmeas : AEStronglyMeasurable (deriv u) ray := by
    apply aestronglyMeasurable_of_tendsto_ae (f := fun n x => (d n)⁻¹ • (u (x + d n) - u x))
      atTop
    · intro n
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact continuousOn_const.smul
        ((hc.comp (continuousOn_id.add continuousOn_const)
          (fun _ hx => add_pos hx (dpos _))).sub hc)
    · exact h.diff.mono fun x hx => hx.hasDerivAt.tendsto_slope_zero_right.comp dlim
  have hLp := (memLp_two_iff_integrable_sq_norm hmeas).2 h.integrable
  refine ⟨hLp.toLp _ , ?_⟩
  filter_upwards [h.diff, hLp.coeFn_toLp] with s hs he using he.symm ▸ hs.hasDerivAt

lemma FiniteEnergy.velocity [CompleteSpace F] (h : FiniteEnergy u) (hu : u 0 = 0) :
    ∃ v : Velocity F, EqOn u (path v) (Ici 0) ∧ energy u = ‖v‖ ^ 2 := by
  obtain ⟨v, hv⟩ := velocity_of_finite h
  refine ⟨v, ?_, (has_energy_core v h.ac hv).2⟩
  intro a ha
  have hac := (h.ac a ha).sub (path_ac v a)
  have zero : ∀ᵐ s, s ∈ uIcc 0 a → HasDerivAt (u - path v) 0 s := by
    have hne : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 (hv.and (path_deriv v)), hne]
      with s hs h0 hs'
    rw [uIcc_of_le ha] at hs'
    obtain ⟨h₁,h₂⟩ := hs (lt_of_le_of_ne hs'.1 (Ne.symm h0))
    simpa using h₁.sub h₂
  obtain ⟨_, hc⟩ := hac.const_of_ae_hasDerivAt_zero zero
  apply sub_eq_zero.1
  simpa only [Pi.sub_apply, hu, path_zero, sub_self] using
    (hc a right_mem_uIcc).trans (hc 0 left_mem_uIcc).symm

open scoped ENNReal

lemma ray_Ioc {s t : ℝ} (hs : 0 ≤ s) : ray (Ioc s t) = ENNReal.ofReal (t-s) := by
  have h : Ioc s t ⊆ Ioi 0 := fun _ hx => lt_of_le_of_lt hs hx.1
  simp only [ray, Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left h,
    Real.volume_Ioc]

/-- Cauchy–Schwarz, with a larger integration domain on the right. -/
lemma path_bound {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {S : Set ℝ} (hS : Ioc s t ⊆ S) :
    ‖path v t - path v s‖ ≤ √t * √(∫ x in S, ‖v x‖ ^ 2 ∂ray) := by
  let ν := ray.restrict (Ioc s t)
  let : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have h2 : MemLp (fun x => ‖v x‖) (ENNReal.ofReal 2) ν := by
    rw [ENNReal.ofReal_ofNat]
    exact (Lp.memLp v).norm.restrict _
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun _ => zero_le_one) (.of_forall fun _ => norm_nonneg _) (memLp_const (1 : ℝ)) h2
  have i : (∫ _x, (1:ℝ) ∂ν) = t-s := by
    simp [ν, measureReal_def, max_eq_left hs, sub_nonneg.mpr hst]
  simp only [one_mul, one_pow, i, ← Real.sqrt_eq_rpow, Real.rpow_ofNat] at h
  rw [path_sub v hst]
  apply (norm_integral_le_integral_norm _).trans (h.trans _)
  apply mul_le_mul (Real.sqrt_le_sqrt (sub_le_self t hs)) _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact Real.sqrt_le_sqrt (setIntegral_mono_set (integrable_sq_velocity v).integrableOn
    (.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hx => hS hx))

lemma path_norm_le {t : ℝ} (ht : 0 ≤ t) : ‖path v t‖ ≤ √t * ‖v‖ := by
  simpa only [path_zero, sub_zero, setIntegral_univ, integral_sq_velocity,
    Real.sqrt_sq (norm_nonneg v)] using path_bound v le_rfl ht (subset_univ _)

lemma path_soft : Soft (path v) := by
  constructor
  · have hvol : Tendsto (fun t => ray (Ioc 0 t)) (𝓝[>] 0) (𝓝 0) := by
      simp only [ray_Ioc le_rfl, sub_zero]
      exact ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.continuousWithinAt)
    have h := ((integrable_sq_velocity v).tendsto_setIntegral_nhds_zero hvol).sqrt
    rw [Real.sqrt_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (.of_forall fun _ => by positivity) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    apply (div_le_iff₀' (Real.sqrt_pos.2 ht)).2
    simpa only [path_zero, sub_zero] using path_bound v le_rfl ht.le (Subset.refl _)
  · have h : Tendsto (fun t => ∫ x in Ioi t, ‖v x‖ ^ 2 ∂ray) atTop (𝓝 0) :=
      tendsto_integral_Ioi_zero tendsto_id
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hh := h.sqrt
    rw [Real.sqrt_zero] at hh
    obtain ⟨a, ha, he⟩ := ((eventually_gt_atTop 0).and
      (hh.eventually (gt_mem_nhds (half_pos hε)))).exists
    have hs : Tendsto (fun t => ‖path v a‖ / √t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    filter_upwards [eventually_ge_atTop a, hs.eventually (gt_mem_nhds (half_pos hε))]
      with t ht hs'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have d := Real.sqrt_pos.2 (ha.trans_le ht)
    calc
      _ ≤ (‖path v t - path v a‖ + ‖path v a‖) / √t :=
          div_le_div_of_nonneg_right (norm_le_norm_sub_add ..) d.le
      _ < ε / 2 + ε / 2 := by
        rw [add_div]
        exact add_lt_add
          (lt_of_le_of_lt
            ((div_le_iff₀' d).2 (path_bound v ha.le ht Ioc_subset_Ioi_self)) he) hs'
      _ = ε := add_halves _


lemma ray_Ioc_ne_top (t : ℝ) : ray (Ioc 0 t) ≠ ∞ := by rw [ray_Ioc le_rfl]; finiteness

/-- Step velocity, corresponding to a single curvature. -/
def step (s : ℝ) (x : F) : Velocity F :=
  indicatorConstLp (s := Ioc 0 s) 2 measurableSet_Ioc
    (ray_Ioc_ne_top _) x

variable [CompleteSpace F]

lemma inner_step (s : ℝ) (x : F) :
    ⟪step s x, v⟫ = ⟪x, path v s⟫ := by
  rw [path_eq]
  exact L2.inner_indicatorConstLp_eq_inner_setIntegral ..

lemma path_step {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : F) :
    path (step s x) t = min s t • x := by
  apply ext_inner_left ℝ
  intro y
  rw [← inner_step, real_inner_smul_right, step, step,
    L2.inner_indicatorConstLp_indicatorConstLp _ _ (ray_Ioc_ne_top _) (ray_Ioc_ne_top _),
    Ioc_inter_Ioc, max_self, measureReal_def, ray_Ioc le_rfl, sub_zero,
    ENNReal.toReal_ofReal (le_min ht hs), min_comm, smul_eq_mul]

lemma path_sum {ι : Type*} (a : Finset ι) (w : ι → Velocity F) (s : ℝ) :
    path (∑ i ∈ a, w i) s = ∑ i ∈ a, path (w i) s := by
  apply ext_inner_left ℝ
  intro y
  rw [← inner_step, inner_sum, inner_sum]
  simp only [inner_step]

lemma continuous_path {s : ℝ} (hs : 0 ≤ s) :
    Continuous (fun v : Velocity F => path v s) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨√s, Real.sqrt_nonneg _⟩)
    (fun u v => ?_)).continuous
  have h : path u s - path v s = path (u - v) s :=
    ext_inner_left ℝ fun _ => by simp only [inner_sub_right, ← inner_step]
  rw [dist_eq_norm, dist_eq_norm, h]
  exact path_norm_le _ hs

end OAI.NumberTheory.Langlands.BlochKato.Canopy
