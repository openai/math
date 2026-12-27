module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Circ
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.Complex.JensenFormula

/-!
# The log kernel

Circle inequalities including composition with analytic functions,
and the circle mean formula itself.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory Metric Real Set
open scoped ENNReal Topology

noncomputable section

namespace BSD.P3.Potential


variable {z : ℂ} {r : ℝ}

lemma integrable_circ {f : ℂ → ℝ} (hf : Measurable f) (hi : CircleIntegrable f z r) :
    Integrable f (circ z r) := by
  refine Integrable.smul_measure ((integrable_map_measure hf.aestronglyMeasurable
    (continuous_circleMap _ _).measurable.aemeasurable).mpr ?_) (by simp; positivity)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : 0 ≤ 2*π)).mp hi

lemma circ_noAtoms (z : ℂ) (hr : 0 < r) : NullSingletonClass (circ z r) := by
  refine ⟨fun w ↦ ?_⟩
  rw [circ, Measure.smul_apply, Measure.map_apply (continuous_circleMap _ _).measurable
    (measurableSet_singleton _),
    ((countable_singleton w).preimage_circleMap z hr.ne').measure_zero _, smul_zero]

namespace Local.Log

/-- Nonnegative deficit of the log kernel below threshold M. -/
def d (M : ℝ) (w : ℂ) : ℝ≥0∞ := deficit M (ENNReal.ofReal ‖w‖).log

variable {M : ℝ} {g : ℂ → ℂ}

lemma continuous_d (M : ℝ) : Continuous (d M) :=
  (continuous_deficit _).comp (ENNReal.continuous_log.comp (ENNReal.continuous_ofReal.comp continuous_norm))

lemma d_eq {w : ℂ} (hw : w ≠ 0) : d M w = ENNReal.ofReal (M - log ‖w‖) := by
  rw [d, ENNReal.log_ofReal, _root_.ite_eq_right (norm_pos_iff.mpr hw).not_ge, deficit_coe]

lemma d_zero : d M 0 = ∞ := by simp [d, deficit_bot]

lemma deficit_integral {μ : Measure ℂ} [IsFiniteMeasure μ] {v : ℂ → ℝ} {D : ℂ → ℝ≥0∞}
    (hi : Integrable v μ) (hb : ∀ᵐ w ∂μ, v w ≤ M)
    (he : ∀ᵐ w ∂μ, D w = ENNReal.ofReal (M - v w)) :
    (∫ w, v w ∂μ) ≤ μ.real univ * M ∧
    (∫⁻ w, D w ∂μ) = ENNReal.ofReal (μ.real univ * M - ∫ w, v w ∂μ) := by
  constructor
  · simpa using integral_mono_ae hi (integrable_const M) hb
  · rw [lintegral_congr_ae he,
      ← ofReal_integral_eq_lintegral_ofReal ((integrable_const M).sub' hi)
        (hb.mono fun _ h ↦ sub_nonneg.mpr h), integral_sub (integrable_const M) hi]
    simp

private lemma circ_d (hg : AnalyticOnNhd ℂ g (closedBall z r)) (hm : Measurable g)
    (ha : ∀ᵐ w ∂circ z r, g w ≠ 0) (hr : 0 < r)
    (hb : ∀ w ∈ closedBall z r, log ‖g w‖ ≤ M) :
    (∫⁻ w, d M (g w) ∂circ z r) =
      ENNReal.ofReal (M - circleAverage (fun w ↦ log ‖g w‖) z r) := by
  have hi := integrable_circ hm.norm.log
    ((hg.mono (show sphere z |r| ⊆ _ by
      rw [abs_of_pos hr]; exact sphere_subset_closedBall)).meromorphicOn.circleIntegrable_log_norm)
  rw [(deficit_integral hi ((ae_circ z hr.le).mono fun w hw ↦
    hb w (sphere_subset_closedBall hw)) (D := fun w ↦ d M (g w)) (ha.mono fun _ h ↦ d_eq h)).2,
    integral_circ hm.norm.log]
  simp

lemma circ_d_le (hg : AnalyticOnNhd ℂ g (closedBall z r)) (hm : Measurable g) (hr : 0 < r)
    (hb : ∀ w ∈ closedBall z r, log ‖g w‖ ≤ M) :
    (∫⁻ w, d M (g w) ∂circ z r) ≤ d M (g z) := by
  by_cases hz : g z = 0
  · simp [hz, d_zero]
  have := circ_noAtoms z hr
  have hs := (isCompact_closedBall z r).finite_sdiff_of_mem_codiscreteWithin
    (hg.preimage_zero_mem_codiscreteWithin hz (mem_closedBall_self hr.le)
      ⟨⟨z, mem_closedBall_self hr.le⟩, (convex_closedBall z r).isPreconnected⟩)
  have ha : ∀ᵐ w ∂circ z r, g w ≠ 0 := by
    filter_upwards [ae_circ z hr.le, compl_mem_ae_iff.mpr (hs.measure_zero _)]
      with w hw hsw using by_contra fun hw' ↦
        hsw ⟨sphere_subset_closedBall hw, hw'⟩
  rw [d_eq hz, circ_d hg hm ha hr hb, AnalyticOnNhd.circleAverage_log_norm hr.ne'
    (by rwa [abs_of_pos hr]) hz, abs_of_pos hr]
  refine ENNReal.ofReal_le_ofReal (sub_le_sub_left (le_add_of_nonneg_left ?_) _)
  refine finsum_nonneg fun w ↦ ?_
  by_cases hw : w ∈ closedBall z r
  · apply mul_nonneg (Int.cast_nonneg (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hg w))
    by_cases he : z = w
    · simp [he]
    rw [← div_eq_mul_inv, ← dist_eq_norm]
    apply log_nonneg
    rw [one_le_div (dist_pos.mpr he), dist_comm]
    exact hw
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hw]
    simp

lemma circ_d_eq (hr : 0 < r) {a : ℂ} (hb : ∀ w ∈ closedBall z r, log ‖w - a‖ ≤ M) :
    (∫⁻ w, d M (w - a) ∂circ z r) = ENNReal.ofReal (M - log (max (dist a z) r)) := by
  have := circ_noAtoms z hr
  have ha : ∀ᵐ w ∂circ z r, w - a ≠ 0 := by
    simp only [sub_ne_zero]
    exact compl_mem_ae_iff.mpr (measure_singleton a)
  rw [circ_d (g := fun w ↦ w - a) (analyticOnNhd_id.sub analyticOnNhd_const) (by fun_prop) ha hr hb]
  by_cases h : dist a z ≤ r
  · rw [max_eq_right h, circleAverage_log_norm_sub_const_of_mem_closedBall
      (by rw [abs_of_pos hr]; exact h)]
  · rw [max_eq_left (not_le.mp h).le, dist_comm, dist_eq_norm,
      AnalyticOnNhd.circleAverage_log_norm_of_ne_zero (g := fun w ↦ w - a)
        (analyticOnNhd_id.sub analyticOnNhd_const)]
    rw [abs_of_pos hr]
    exact fun u hu ↦ sub_ne_zero.mpr fun e ↦ h (e ▸ hu)

/-- Compactly supported mass, with support inside a fixed ball. -/
structure Kernel where
  R : ℝ
  pos : 0 < R
  ν : Measure ℂ
  finite : IsFiniteMeasure ν
  support : ∀ᵐ a ∂ν, a ∈ closedBall 0 R

namespace Kernel

attribute [instance] finite

variable (k : Kernel)

def cap := k.ν.real univ * (2*k.R)

def pot (w : ℂ) : EReal :=
  ↑k.cap - ↑(∫⁻ a, d (2*k.R) (w - a) ∂k.ν)

lemma pot_le (w : ℂ) : k.pot w ≤ k.cap := by
  rw [pot, sub_eq_add_neg]
  apply add_le_of_nonpos_right; simp; exact EReal.coe_ennreal_nonneg _

lemma ne_top (w : ℂ) : k.pot w ≠ ⊤ := ((k.pot_le w).trans_lt (by simp)).ne

lemma deficit_pot (w : ℂ) : deficit k.cap (k.pot w) =
    ∫⁻ a, d (2*k.R) (w - a) ∂k.ν :=
  deficit_sub _ _

lemma usc : UpperSemicontinuous k.pot := by
  have hl : LowerSemicontinuous (fun w ↦ ∫⁻ a, d (2*k.R) (w - a) ∂k.ν) := by
    intro z
    apply lowerSemicontinuousAt_iff_le_liminf.mpr
    refine le_trans ?_ (lintegral_liminf_le fun _ ↦
      (continuous_d _).measurable.comp (measurable_const.sub measurable_id))
    refine lintegral_mono fun a ↦ ?_
    exact ((continuous_d _).comp (continuous_id.sub continuous_const)).continuousAt.liminf_eq.ge
  refine ((continuous_coe_sub k.cap).comp
    continuous_coe_ennreal_ereal).comp_lowerSemicontinuous_antitone hl ?_
  intro x y h
  simp only [Function.comp_apply]
  rw [sub_eq_add_neg, sub_eq_add_neg]; gcongr; simpa

lemma log_le {w a : ℂ} (hw : w ∈ closedBall 0 k.R) (ha : a ∈ closedBall 0 k.R) :
    log ‖w - a‖ ≤ 2*k.R := by
  simp only [mem_closedBall, dist_zero_right] at hw ha
  rw [two_mul]
  exact (log_le_self (norm_nonneg _)).trans ((norm_sub_le _ _).trans (add_le_add hw ha))

private lemma swap (hm : Measurable g) (z : ℂ) (r : ℝ) :
    (∫⁻ w, deficit k.cap (k.pot (g w)) ∂circ z r) =
      ∫⁻ a, ∫⁻ w, d (2*k.R) (g w - a) ∂circ z r ∂k.ν := by
  simp_rw [deficit_pot]
  apply lintegral_lintegral_swap
  exact ((continuous_d _).measurable.comp
    ((hm.comp measurable_fst).sub measurable_snd)).aemeasurable

lemma toReal_le (hz : k.pot z ≠ ⊥) : (k.pot z).toReal ≤ k.cap := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (k.ne_top _) hz]
  exact k.pot_le z

lemma leMean_circ (hg : AnalyticOnNhd ℂ g (closedBall z r)) (hm : Measurable g)
    (hz : k.pot (g z) ≠ ⊥) (hr : 0 < r)
    (hK : MapsTo g (closedBall z r) (closedBall 0 k.R)) :
    LeMean (k.pot (g z)).toReal (fun w ↦ k.pot (g w)) (circ z r) := by
  refine LeMean.of_deficit_le (k.usc.measurable.comp hm).aemeasurable
    (Eventually.of_forall fun _ ↦ k.pot_le _) (k.toReal_le hz) ?_
  rw [k.swap hm, ← deficit_coe, EReal.coe_toReal (k.ne_top _) hz, k.deficit_pot]
  exact lintegral_mono_ae (k.support.mono fun _ ha ↦ circ_d_le
    (hg.sub analyticOnNhd_const) (hm.sub measurable_const) hr (fun _ hw ↦ k.log_le (hK hw) ha))

lemma tendsto_ap (hz : z ∈ ball 0 k.R) : Tendsto k.pot (ap z) (𝓝 (k.pot z)) := by
  refine tendsto_ap_of_leMean (k.usc z) k.usc.measurable (k.ne_top z) fun he ↦ ?_
  obtain ⟨s, hs, hs'⟩ := nhds_basis_closedBall.mem_iff.mp
    (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  filter_upwards [Ioc_mem_nhdsGT hs] with r hr
  refine leMean_area_of_circ hr.1 k.usc.measurable (fun w _ ↦ k.pot_le w)
    (k.toReal_le he) fun r' hr' hle ↦ ?_
  exact k.leMean_circ (g := id) (z := z) analyticOnNhd_id measurable_id he hr'
    (fun _ hw ↦ hs' (closedBall_subset_closedBall (hle.trans hr.2) hw))

def avg (z : ℂ) (r : ℝ) (a : ℂ) := log (max (dist a z) r)

lemma integrable_avg (z : ℂ) (hr : 0 < r) : Integrable (avg z r) k.ν := by
  have hc : Continuous (avg z r) :=
    ((continuous_id.dist continuous_const).max continuous_const).log
      (fun _ ↦ (hr.trans_le (le_max_right _ _)).ne')
  obtain ⟨C, hC⟩ := (isCompact_closedBall 0 k.R).exists_bound_of_continuousOn hc.continuousOn
  exact (integrable_const C).mono' hc.aestronglyMeasurable (k.support.mono hC)

lemma integral_circ (hr : 0 < r)
    (hK : closedBall z r ⊆ closedBall 0 k.R) :
    LeMean (∫ a, avg z r a ∂k.ν) k.pot (circ z r) ∧
    ∫ w, (k.pot w).toReal ∂circ z r = ∫ a, avg z r a ∂k.ν := by
  have hr' : r ≤ 2*k.R := by
    have e : dist (z+r) z = r := by simp [abs_of_pos hr]
    rw [two_mul, ← e]
    exact (dist_triangle_right _ _ 0).trans (add_le_add (hK e.le)
      (hK (mem_closedBall_self hr.le)))
  have hb : ∀ᵐ a ∂k.ν, avg z r a ≤ 2*k.R := by
    have hz' := hK (mem_closedBall_self hr.le)
    filter_upwards [k.support] with a ha
    rw [avg, two_mul]
    refine (log_le_self (hr.le.trans (le_max_right _ _))).trans (max_le ?_ ?_)
    · exact (dist_triangle_right a z 0).trans (add_le_add ha hz')
    · linarith
  have h₂ := deficit_integral (k.integrable_avg z hr) hb
    (D := fun a ↦ ∫⁻ w, d (2*k.R) (w - a) ∂circ z r)
    (k.support.mono fun _ ha ↦ circ_d_eq hr (fun _ hw ↦ k.log_le (hK hw) ha))
  have h : LeMean (∫ a, avg z r a ∂k.ν) k.pot (circ z r) := by
    refine LeMean.of_deficit_le k.usc.measurable.aemeasurable
      (Eventually.of_forall k.pot_le) h₂.1 ?_
    rw [k.swap (g := fun x ↦ x) measurable_id]
    exact h₂.2.le
  refine ⟨h, ?_⟩
  have h₁ := deficit_integral h.integrable (h.ae.mono fun _ ha ↦ k.toReal_le ha.2)
    (D := fun w ↦ deficit k.cap (k.pot w))
    (h.ae.mono fun w ha ↦ by rw [← deficit_coe, EReal.coe_toReal ha.1 ha.2])
  rw [probReal_univ, one_mul, k.swap (g := fun x ↦ x) measurable_id] at h₁
  exact sub_right_inj.mp ((ENNReal.ofReal_eq_ofReal_iff (sub_nonneg.mpr h₁.1)
    (sub_nonneg.mpr h₂.1)).mp (h₁.2.symm.trans h₂.2))

lemma pot_eq (hz : z ∈ closedBall 0 k.R) (hi : Integrable (fun a ↦ log ‖z-a‖) k.ν)
    (hne : ∀ᵐ a ∂k.ν, z ≠ a) :
    k.pot z = ↑(∫ a, log ‖z-a‖ ∂k.ν) := by
  obtain ⟨hle, he⟩ := deficit_integral hi (k.support.mono fun _ ha ↦ k.log_le hz ha)
    (D := fun a ↦ d (2*k.R) (z-a)) (hne.mono fun _ ha ↦ d_eq (sub_ne_zero.mpr ha))
  rw [pot, cap, he, ← deficit_coe, sub_deficit (EReal.coe_le_coe_iff.mpr hle)]

lemma log_integrable (hz : z ∈ closedBall 0 k.R) (hne : k.pot z ≠ ⊥) :
    Integrable (fun a ↦ log ‖z-a‖) k.ν ∧ ∀ᵐ a ∂k.ν, z ≠ a := by
  let D (a) := d (2*k.R) (z-a)
  have h : (∫⁻ a, D a ∂k.ν) ≠ ∞ := by
    rw [pot] at hne
    exact fun e ↦ hne (by rw [e]; simp)
  have hm : AEMeasurable D k.ν := ((continuous_d _).measurable.comp
    (measurable_const.sub measurable_id)).aemeasurable
  have hn : ∀ᵐ a ∂k.ν, z ≠ a := by
    filter_upwards [ae_lt_top' hm h] with a ha e
    exact ha.ne (by simp [D,e,d_zero])
  refine ⟨((integrable_const (2*k.R)).sub (integrable_toReal_of_lintegral_ne_top hm h)).congr ?_,
    hn⟩
  filter_upwards [k.support, hn] with a ha hn'
  simp [D, d_eq (sub_ne_zero.mpr hn'), ENNReal.toReal_ofReal (sub_nonneg.mpr (k.log_le hz ha))]

end Kernel
end Local.Log

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer
