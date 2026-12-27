module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Restore.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Local.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Decomposition
public import Mathlib.MeasureTheory.Function.Egorov

/-!
# Energy and polar sets

* Divergence of the heat integral almost everywhere on polar sets.
* On a nonpolar set: Egorov, compact restriction with uniform heat tail,
  continuity of logarithmic potential.
* Reduction from local to energy notion of polar sets.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.P3 BSD.P4.Spec
open MeasureTheory Filter Metric Set Real Asymptotics
open Bornology Potential.Normalized
open scoped Topology ENNReal

namespace BSDSpec.Ports.Appendix.Restore
open Disk

variable {W : ℂ → ℝ} {μ : Mass} {K : Set ℂ} {z : ℂ} {θ q : ℝ}

variable {x y : ℂ} {ν : Measure ℂ}

theorem heat_eq (h : x ≠ y) :
    heat x y = ENNReal.ofReal (- Real.log (dist x y)) := by
  rw [heat, _root_.ite_eq_right h, logKernel, dist_eq_norm]

theorem heat_comm (x y : ℂ) : heat x y = heat y x := by
  by_cases h : x = y
  · rw [h]
  · rw [heat_eq h, heat_eq (Ne.symm h), dist_comm]

theorem heat_meas : Measurable (fun p : ℂ × ℂ => heat p.1 p.2) := by
  unfold heat logKernel
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd)
    measurable_const ?_
  fun_prop

theorem measurable_heat (z : ℂ) : Measurable (heat z) :=
  heat_meas.comp (measurable_const.prodMk measurable_id)

def hot (ν : Measure ℂ) (z : ℂ) : ℝ≥0∞ := ∫⁻ x, heat z x ∂ν

theorem measurable_hot [SFinite ν] : Measurable (hot ν) :=
  heat_meas.lintegral_prod_right'

theorem pick {S : Set ℂ} [IsLocallyFiniteMeasure ν]
    (hm : MeasurableSet S) (hp : 0 < ν S) :
    ∃ K ⊆ S, IsCompact K ∧ 0 < ν K := by
  rw [hm.measure_eq_iSup_isCompact] at hp
  simpa only [lt_iSup_iff, exists_prop] using hp

theorem Polar.hot [IsLocallyFiniteMeasure ν] (h : Polar K) (hK : MeasurableSet K) :
    ∀ᵐ z ∂ν, z ∈ K → Restore.hot ν z = ∞ := by
  have hh (n : ℕ) : ∀ᵐ z ∂ν, z ∈ K → (n : ℝ≥0∞) < Restore.hot ν z := by
    rw [ae_iff]; simp only [not_forall, not_lt, exists_prop]
    by_contra he
    obtain ⟨J, hs, hc, hp⟩ := pick
      (hK.inter (measurableSet_le measurable_hot measurable_const)) (pos_iff_ne_zero.mpr he)
    have hJ := hc.measurableSet
    have : IsFiniteMeasure (ν.restrict J) :=
      isFiniteMeasure_restrict.mpr hc.measure_lt_top.ne
    have hx := h J hc (hs.trans inter_subset_left) (ν.restrict J) inferInstance
      (by rw [Ne, Measure.restrict_eq_zero]; exact hp.ne')
      (by simp [Measure.restrict_apply hJ.compl])
    apply hx.not_lt
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => n) ?_) ?_
    · filter_upwards [ae_restrict_mem hJ] with z hz
      exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hs hz).2
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top (by simp) (measure_lt_top ..)
  filter_upwards [ae_all_iff.mpr hh] with z hz hKz
  by_contra hn
  obtain ⟨n,hlt⟩ := ENNReal.exists_nat_gt hn
  exact (hz n hKz).not_gt hlt

def heatTail (ν : Measure ℂ) (n : ℕ) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ x, heat z x - n ∂ν

def Cool (ν : Measure ℂ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ z, heatTail ν n z < ε

theorem heatTail_meas [SFinite ν] (n : ℕ) : Measurable (heatTail ν n) :=
  (heat_meas.sub measurable_const).lintegral_prod_right'

theorem heatTail_limit (h : hot ν z ≠ ∞) :
    Tendsto (fun n => heatTail ν n z) atTop (𝓝 0) := by
  rw [← lintegral_zero (μ := ν)]
  unfold heatTail
  refine tendsto_lintegral_of_dominated_convergence (heat z)
    (fun _ => (measurable_heat z).sub measurable_const)
    (fun _ => Eventually.of_forall fun _ => tsub_le_self) h ?_
  filter_upwards [ae_lt_top (measurable_heat z) h] with x hx
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hx.ne
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (tsub_eq_zero_of_le (hn.le.trans (by exact_mod_cast hm))).symm

private theorem half (h : dist z y ≤ dist z x) :
    heat z x ≤ heat y x + 1 := by
  by_cases he : y = x
  · simp [heat, he]
  have hd : dist y x ≤ 2 * dist z x := by
    linarith [dist_triangle y z x, dist_comm z y]
  have hp := dist_pos.mpr he
  have hp' : 0 < dist z x := by linarith
  have hh := Real.log_le_log hp hd
  rw [Real.log_mul (by norm_num) hp'.ne'] at hh
  rw [heat_eq he, heat_eq (dist_pos.mp hp'), ← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem nonpolar {E : Set ℂ} (h : ¬Polar E) :
    ∃ K ⊆ E, IsCompact K ∧ ∃ ν : Measure ℂ,
      IsFiniteMeasure ν ∧ ν ≠ 0 ∧ (∀ᵐ x ∂ν, x ∈ K) ∧ Cool ν := by
  unfold Polar at h
  push Not at h
  obtain ⟨J,hJ,hs,ν,hf,hp,hc,hfin⟩ := h
  let := TopologicalSpace.metrizableSpaceMetric ℝ≥0∞
  obtain ⟨r,-,hr,hlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp (Measure.measure_univ_pos.mpr hp)
  obtain ⟨T,hm,hT,hu⟩ := tendstoUniformlyOn_of_ae_tendsto' (f := heatTail ν) (g := fun _ => 0)
    (fun n => (heatTail_meas (ν := ν) n).stronglyMeasurable) stronglyMeasurable_const
    ((ae_lt_top measurable_hot hfin).mono fun _ hz => heatTail_limit hz.ne)
    hr
  have hj : 0 < ν (J ∩ Tᶜ) := by
    have hJ' : J =ᵐ[ν] univ := ae_eq_univ.mpr hc
    rw [measure_congr (hJ'.inter (EventuallyEq.refl _ _)), univ_inter,
        measure_compl hm (measure_ne_top _ _)]
    exact tsub_pos_of_lt (hT.trans_lt hlt)
  obtain ⟨K,hk,hK,hpos⟩ := pick (hJ.measurableSet.inter hm.compl) hj
  refine ⟨K,(hk.trans inter_subset_left).trans hs,hK,ν.restrict K,inferInstance,
    mt Measure.restrict_eq_zero.mp hpos.ne',ae_restrict_mem hK.measurableSet, ?_⟩
  intro ε he
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (gt_mem_nhds he)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hu δ hδ).exists
  filter_upwards [eventually_ge_atTop (n+1)] with m hm z
  obtain ⟨y,hy,hmin⟩ := hK.exists_isMinOn (nonempty_of_measure_ne_zero hpos.ne')
    ((continuous_const.dist continuous_id').continuousOn (s := K) (f := dist z))
  have hl : heatTail ν n y < ε := hb (by
    rw [mem_ball, dist_comm]
    exact hn y (hk hy).2)
  refine lt_of_le_of_lt ?_ hl
  unfold heatTail
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s := K)) le_rfl)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  apply tsub_le_iff_right.mpr
  calc
    heat z x ≤ heat y x + 1 := half (hmin hx)
    _ ≤ heat y x - n + n + 1 := add_le_add_left le_tsub_add _
    _ ≤ heat y x - n + m := by rw [add_assoc]; gcongr; exact_mod_cast hm

theorem Cool.uniform [IsFiniteMeasure ν] (hc : Cool ν) :
    ∃ C < ∞, ∀ z, hot ν z ≤ C := by
  obtain ⟨n,hn⟩ := (hc 1 zero_lt_one).exists
  refine ⟨1 + (n : ℝ≥0∞) * ν univ, by finiteness, fun z => ?_⟩
  refine le_trans ?_ (add_le_add_left (hn z).le _)
  rw [heatTail, ← lintegral_const, ← lintegral_add_right _ measurable_const]
  exact lintegral_mono fun _ => le_tsub_add

theorem Cool.mono (hc : Cool ν) {ρ : Measure ℂ} (hle : ρ ≤ ν) : Cool ρ := by
  intro ε he
  filter_upwards [hc ε he] with n hn z
  exact lt_of_le_of_lt (lintegral_mono' hle le_rfl) (hn z)

def frosted (n : ℕ) (z x : ℂ) : ℝ :=
  Real.log (max (dist z x) (Real.exp (-n)))

theorem frosted_cont (n : ℕ) : Continuous (Function.uncurry (frosted n)) :=
  Continuous.log (by fun_prop) (by intro p; positivity)

theorem frosted_error (n : ℕ) (z x : ℂ) :
    ‖logKernel z x - frosted n z x‖ₑ ≤ heat z x - n := by
  by_cases he : z = x
  · simp [heat, he]
  rw [heat_eq he, logKernel, ← dist_eq_norm, frosted]
  rcases le_total (Real.exp (-(n : ℝ))) (dist z x) with h|h
  · simp [max_eq_left h]
  rw [max_eq_right h, Real.log_exp]
  have hp := Real.log_le_log (dist_pos.mpr he) h
  rw [Real.log_exp] at hp
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonpos (by linarith), neg_sub, sub_eq_add_neg]
  rw [add_comm, ← sub_eq_add_neg, ENNReal.ofReal_sub _ (by positivity),
      ENNReal.ofReal_natCast]

section
variable [IsFiniteMeasure ν] (hK : IsCompact K) (hs : ∀ᵐ x ∂ν, x ∈ K)

include hK hs in
private theorem frosted_int (n : ℕ) (z : ℂ) : Integrable (frosted n z) ν := by
  rw [← Measure.restrict_eq_self_of_ae_mem hs]
  exact ((frosted_cont n).comp
    (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK

omit [IsFiniteMeasure ν] in
theorem misses (h : hot ν z < ∞) : ∀ᵐ x ∂ν, z ≠ x := by
  filter_upwards [ae_lt_top (measurable_heat _) h.ne] with x hx he
  simp [heat, he] at hx

include hK hs in
theorem log_int (h : hot ν z < ∞) : Integrable (logKernel z) ν := by
  have hm : Measurable (logKernel z) := by unfold logKernel; fun_prop
  have hi := frosted_int hK hs 0 z
  rw [← sub_add_cancel (logKernel z) (frosted 0 z)]
  refine Integrable.add ?_ hi
  refine ⟨hm.aestronglyMeasurable.sub hi.1, ?_⟩
  exact lt_of_le_of_lt
    (lintegral_mono fun x => (frosted_error 0 z x).trans tsub_le_self) h

theorem Cool.hot (h : Cool ν) (z : ℂ) : Restore.hot ν z < ∞ := by
  obtain ⟨_,hf,hb⟩ := h.uniform
  exact (hb z).trans_lt hf

theorem Cool.atomless (h : Cool ν) : NullSingletonClass ν :=
  ⟨fun z => by simpa [eq_comm (a := z), ae_iff] using misses (h.hot z)⟩

include hK hs in
theorem Cool.continuous (h : Cool ν) :
    Continuous (fun z => ∫ x, logKernel z x ∂ν) := by
  suffices TendstoUniformly (fun n z => ∫ x, frosted n z x ∂ν)
      (fun z => ∫ x, logKernel z x ∂ν) atTop by
    refine this.continuous (Frequently.of_forall fun n => ?_)
    rw [← Measure.restrict_eq_self_of_ae_mem hs]
    exact continuous_parametric_integral_of_continuous (frosted_cont n) hK
  rw [EMetric.tendstoUniformly_iff]
  intro ε he
  filter_upwards [h ε he] with n hn z
  rw [edist_eq_enorm_sub, ← integral_sub (log_int hK hs (h.hot z)) (frosted_int hK hs n z)]
  exact lt_of_le_of_lt
    ((enorm_integral_le_lintegral_enorm _).trans (lintegral_mono (frosted_error n z))) (hn z)

end

theorem of_copolar (p : ℂ → Prop) (U : Set ℂ) (hU : IsOpen U) (hp : CopolarOn p U) :
    Polar {z ∈ U | ¬p z} := by
  by_contra he
  obtain ⟨K,hs,hK,ν,hf,hpos,hmem,hcool⟩ := nonpolar he
  obtain ⟨f,hf',him⟩ := (Potential.Local.copolar_spec hU p).mp hp
  obtain ⟨L,hL,hi,hsub⟩ := exists_compact_between hK hU (fun _ hz => (hs hz).1)
  obtain ⟨ρ,hr⟩ := hf'.exists_riesz
  obtain ⟨k,hk⟩ := hr.representation hL hsub
  have := k.finite
  have hl : (∫⁻ z, hot k.ν z ∂ν) < ∞ := by
    obtain ⟨C,hC,hb⟩ := hcool.uniform
    unfold hot
    rw [lintegral_lintegral_swap heat_meas.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono (g := fun _ => C) (fun x => ?_)) ?_
    · simp_rw [heat_comm _ x]
      exact hb x
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top hC (measure_lt_top ..)
  have := ae_neBot.mpr hpos
  obtain ⟨z,hz,hhot⟩ := (hmem.and (ae_lt_top measurable_hot hl.ne)).exists
  have hz' : z ∈ interior k.K := hk.symm ▸ hi hz
  have hx := k.pot_eq (k.bound hz') (log_int (isCompact_closedBall ..) k.support hhot) (misses hhot)
  refine (hs hz).2 (him z (hs hz).1 ?_)
  rw [k.eqn z hz', hx, ← EReal.coe_add]
  simp

end BSDSpec.Ports.Appendix.Restore

end OAI.NumberTheory.BirchSwinnertonDyer
