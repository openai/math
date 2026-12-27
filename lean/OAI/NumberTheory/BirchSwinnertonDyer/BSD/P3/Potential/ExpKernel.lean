module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.ExpLocal.ExpZoom
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.API


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Filter Real Metric Set
open scoped Topology

noncomputable section

namespace BSD.P3.Potential

namespace ExpLocal

local notation "D" => unitArea

variable {p a : ℂ} {r q : ℝ}

/-- Error kernel for a zoom at p. -/
@[expose] def kernel (p : ℂ) (r : ℝ) (w a : ℂ) :=
  log ‖zoom p r w - a‖ - log (max r ‖p - a‖)

private lemma gauge_log_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : |x - y| ≤ r)
    (hr : r ≤ y) : gauge (log x - log y) ≤ 2 * r / x := by
  have hn := (abs_nonneg _).trans h
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  unfold gauge
  rcases le_total (log x) (log y) with hxy | hxy
  · rw [abs_sub_comm, abs_of_nonneg (by linarith), exp_sub, exp_log hx, exp_log hy]
    field_simp
    linarith
  · rw [abs_of_nonneg (by linarith), exp_sub, exp_log hx, exp_log hy]
    field_simp
    calc
      _ ≤ 2*y * r := mul_le_mul_of_nonneg (by linarith) h₂ hx.le hn
      _ = _ := by ring

private lemma close (p a : ℂ) (hr : 0 < r) {w : ℂ} (hw : ‖w‖ < 1) :
    |‖zoom p r w - a‖ - ‖p - a‖| ≤ r := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [sub_sub_sub_cancel_right, zoom, add_sub_cancel_left, norm_smul, norm_of_nonneg hr.le]
  exact mul_le_of_le_one_right hr.le hw.le

private lemma kernel_bound (p a : ℂ) (hr : 0 < r) :
    ∀ᵐ w ∂D, 0 < ‖zoom p r w - a‖ ∧ gauge (kernel p r w a) ≤ 2 * r / ‖zoom p r w - a‖ := by
  have hae : ∀ᵐ w ∂D, 0 < ‖zoom p r w - a‖ :=
    ae_zoom p hr (P := fun z ↦ 0 < ‖z - a‖) (ae_restrict_of_ae (by
      simp [ae_iff, norm_pos_iff, sub_eq_zero]))
  filter_upwards [hae, ae_unit] with w h hw
  refine ⟨h, gauge_log_sub h (lt_max_of_lt_left hr) ?_ (le_max_left _ _)⟩
  have h' := close p a hr hw
  rw [abs_le] at h' ⊢
  cases le_total r ‖p-a‖ with
  | inl h => rwa [max_eq_right h]
  | inr h => rw [max_eq_left h]; constructor <;> linarith

/-- Uniform L¹ bound,
including through the singular transition when a moves with r. -/
private lemma uniform :
    ∃ B : ℝ, ∀ (p a : ℂ) {r : ℝ}, 0 < r →
      Integrable (fun w ↦ gauge (kernel p r w a)) D ∧
      ∫ w, gauge (kernel p r w a) ∂D ≤ B := by
  let E := ball (0 : ℂ) 1
  let F := E.indicator fun z ↦ 2 / ‖z‖
  have nn : 0 ≤ F := indicator_nonneg (fun z _ ↦ by positivity)
  have iF : Integrable F := by
    rw [integrable_indicator_iff measurableSet_ball]
    refine integrableOn_ball_of_norm_le_rpow (α := 1) (C := 2) (by simp) (by norm_num) ?_
      ((measurable_const.div measurable_id.norm).aestronglyMeasurable)
    refine .of_forall fun z ↦ ?_
    rw [rpow_neg_one, div_eq_mul_inv, norm_of_nonneg (by positivity)]
  refine ⟨(∫ _w, (2 : ℝ) ∂D) + ∫ z, F z, fun p a r hr ↦ ?_⟩
  let b := r⁻¹ • (p - a)
  have T := measurePreserving_add_right volume b
  have e := (Homeomorph.addRight b).measurableEmbedding
  have iT : Integrable (fun w ↦ F (w+b)) := (T.integrable_comp_emb e).mpr iF
  have iT' : Integrable (fun w ↦ F (w+b)) D := iT.restrict
  have i : Integrable (fun w ↦ 2 + F (w+b)) D := (integrable_const _).add iT'
  have bound : ∀ᵐ w ∂D, gauge (kernel p r w a) ≤ 2 + F (w+b) := by
    filter_upwards [kernel_bound p a hr] with w hw
    refine hw.2.trans ?_
    have : zoom p r w - a = r • (w+b) := by
      rw [zoom, smul_add, smul_inv_smul₀ hr.ne']; abel
    rw [this, norm_smul, norm_of_nonneg hr.le, mul_comm 2 r, mul_div_mul_left _ _ hr.ne']
    by_cases h : w+b ∈ E
    · simp [F, h]
    · simpa [F, h] using (div_le_self (by norm_num : (0:ℝ) ≤ 2)
        (show 1 ≤ ‖w+b‖ by simpa [E] using h))
  have ig := i.mono' (f := fun w ↦ gauge (kernel p r w a))
    (Measurable.aestronglyMeasurable (by unfold kernel zoom; fun_prop))
    (by simpa [abs_of_nonneg, gauge_nonneg] using bound)
  refine ⟨ig, (integral_mono_ae ig i bound).trans ?_⟩
  rw [integral_add (integrable_const _) iT', ← T.integral_comp e F]
  exact add_le_add le_rfl (setIntegral_le_integral iT (.of_forall fun x ↦ nn (x+b)))

private lemma tends (h : a ≠ p) :
    Tendsto (fun r ↦ ∫ w, gauge (kernel p r w a) ∂D) (𝓝[>] 0) (𝓝 0) := by
  have d : 0 < ‖p - a‖/2 := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h.symm))
  have t : Tendsto (fun r ↦ ∫ _w, 2 * r / (‖p - a‖/2) ∂D) (𝓝[>] 0) (𝓝 0) := by
    simpa [integral_const, smul_eq_mul] using
      ((((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
        (a := (0 : ℝ)) tendsto_id).const_mul 2).div_const (‖p - a‖/2)).const_mul
        (unitArea.real univ))
  refine squeeze_zero' (.of_forall fun r ↦ integral_nonneg fun _ ↦ gauge_nonneg _) ?_ t
  filter_upwards [Ioc_mem_nhdsGT d] with r hr
  apply integral_mono_of_nonneg (.of_forall fun _ ↦ gauge_nonneg _) (integrable_const _)
  filter_upwards [kernel_bound p a hr.1, ae_unit] with w h hw
  refine h.2.trans (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hr.1.le) d ?_)
  linarith [(abs_le.mp (close p a hr.1 hw)).1, hr.2]

section
variable {μ : Measure ℂ} [IsFiniteMeasure μ]

/-- Jensen for exp applied with the subprobability q • μ, by the
supporting line inequality. -/
private lemma jensen (hq : 0 < q) (hm : q * μ.real univ ≤ 1) {f : ℂ → ℝ} (hf : Integrable f μ)
    (hg : Integrable (fun z ↦ gauge (f z)) μ) :
    gauge (q * ∫ z, f z ∂μ) ≤ q * ∫ z, gauge (f z) ∂μ := by
  let x := |q * ∫ z, f z ∂μ|
  let c := exp x * (1 - x) - 1
  have line (y : ℝ) : exp x * y + c ≤ exp y - 1 := by
    have := mul_le_mul_of_nonneg_left (add_one_le_exp (y - x)) (exp_pos x).le
    rw [← exp_add, add_sub_cancel] at this
    unfold c
    linarith
  have hc : c ≤ 0 := by simpa using line 0
  have i := hf.abs.const_mul (exp x)
  calc
    _ = exp x * x + c := by change exp x - 1 = _; unfold c; ring
    _ ≤ exp x * (q * ∫ z, |f z| ∂μ) + q * μ.real univ * c := by
      apply add_le_add
      · unfold x
        rw [abs_mul, abs_of_pos hq]
        gcongr
        exact abs_integral_le_integral_abs
      · exact le_mul_of_le_one_left hc hm
    _ = q * ∫ z, exp x * |f z| + c ∂μ := by
      rw [integral_add i (integrable_const _), integral_const_mul, integral_const, smul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (integral_mono (i.add (integrable_const _)) hg (fun _ ↦ line _)) hq.le

/-- For a small positive measure μ with no atom at p, the kernel error
integrated against μ fades on the exponential scale. -/
lemma kernel_fades (hq : 0 < q) (hm : q * μ.real univ ≤ 1) (hp : μ {p} = 0) :
    Fades q (fun r w ↦ ∫ a, kernel p r w a ∂μ) := by
  obtain ⟨B,hB⟩ := uniform
  let G r w a := gauge (kernel p r w a)
  have m (r) : Measurable (Function.uncurry (kernel p r)) := by
    unfold Function.uncurry kernel zoom
    fun_prop
  have m' (r) : StronglyMeasurable (Function.uncurry (G r)) :=
    (measurable_gauge.comp (m r)).stronglyMeasurable
  have ma (r) : AEStronglyMeasurable (fun a ↦ ∫ w, G r w a ∂D) μ :=
    (m' r).integral_prod_left'.aestronglyMeasurable
  have bound {r} (hr : 0 < r) : ∀ᵐ a ∂μ, ‖∫ w, G r w a ∂D‖ ≤ B := by
    refine .of_forall fun a ↦ ?_
    rw [norm_of_nonneg (integral_nonneg fun w ↦ gauge_nonneg _)]
    exact (hB p a hr).2
  have i {r} (hr : 0 < r) : Integrable (Function.uncurry (G r)) (Measure.prod D μ) := by
    rw [integrable_prod_iff' (m' r).aestronglyMeasurable]
    refine ⟨.of_forall (fun a ↦ (hB p a hr).1), ?_⟩
    simpa [G, abs_of_nonneg, gauge_nonneg] using (integrable_const _).mono' (ma r) (bound hr)
  have j {r} (hr : 0 < r) : Integrable (Function.uncurry (kernel p r)) (Measure.prod D μ) :=
    (i hr).mono' (m r).aestronglyMeasurable (.of_forall fun _ ↦ abs_le_gauge _)
  have limit : Tendsto (fun r ↦ ∫ a, ∫ w, G r w a ∂D ∂μ) (𝓝[>] 0) (𝓝 0) := by
    rw [← show 𝓝 (∫ _a, (0 : ℝ) ∂μ) = 𝓝 (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall ma) ?_
      (integrable_const B) ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr using bound hr
    · filter_upwards [show ∀ᵐ a ∂μ, a ≠ p by simp [ae_iff, hp]] with a h using tends h
  refine Fades.of_majorant (G := fun r w ↦ q * ∫ a, G r w a ∂μ) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr using (j hr).integral_prod_left.aemeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr using (i hr).integral_prod_left.const_mul q
  · have h := limit.const_mul q
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [integral_const_mul, integral_integral_swap (i hr)]
  · filter_upwards [self_mem_nhdsWithin] with r hr
    filter_upwards [(i hr).prod_right_ae, (j hr).prod_right_ae] with w ig ik using
      jensen hq hm ik ig

/-! ## Zoom on a positive measure -/

/-- After subtracting a (truncated-potential) constant and the atom
times log ‖w‖, the log potential fades. We include its curvature in the
statement to facilitate application of Weyl. -/
private lemma positive (hq : 0 < q) (hm : q * μ.real {p}ᶜ ≤ 1)
    {K : Set ℂ} (hK : IsCompact K) (hs : μ Kᶜ = 0) :
    ∃ v, HasCurvature v (.ofMeasure μ) ∧
      Fades q (fun r w ↦ v (zoom p r w) - (∫ a, log (max r ‖p-a‖) ∂μ) - μ.real {p} * log ‖w‖) := by
  obtain ⟨hv,hi⟩ := hasCurvature_integral_log μ hK hs
  refine ⟨_, hv, ?_⟩
  have m' : q * (μ.restrict {p}ᶜ).real univ ≤ 1 := by simpa [measureReal_def] using hm
  refine (kernel_fades (p := p) hq m' (by simp)).congr ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  filter_upwards [ae_zoom p hr (P := fun z ↦ Integrable (fun a ↦ log ‖z-a‖) μ)
    (ae_restrict_of_ae hi), ae_norm_ne 0] with w hw hne
  have it : Integrable (fun a ↦ log (max r ‖p-a‖)) μ := by
    have : μ.restrict K = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hs)
    rw [← this]
    refine ContinuousOn.integrableOn_compact hK (Continuous.continuousOn ?_)
    exact Continuous.log (by fun_prop) (fun _ ↦ (lt_max_of_lt_left hr).ne')
  have ik : Integrable (kernel p r w) μ := hw.sub it
  have kp : kernel p r w p = log ‖w‖ := by
    rw [kernel, zoom, add_sub_cancel_left, norm_smul, norm_of_nonneg hr.le, sub_self, norm_zero,
      max_eq_left hr.le, log_mul hr.ne' hne, add_sub_cancel_left]
  have : (∫ a, log ‖zoom p r w - a‖ ∂μ) - (∫ a, log (max r ‖p-a‖) ∂μ) =
      ∫ a, kernel p r w a ∂μ := (integral_sub hw it).symm
  rw [this, ← integral_add_compl (measurableSet_singleton p) ik, integral_singleton,
    kp, smul_eq_mul, add_sub_cancel_left]
end

@[expose] def cut (p : ℂ) (ρ : ℝ) (μ : Measure ℂ) (r : ℝ) : ℝ :=
  ∫ a in closedBall p ρ, log (max r ‖p-a‖) ∂μ

private lemma positive_local (hq : 0 < q) {μ : Measure ℂ} {R : ℝ} (hR : 0 < R)
    (hμ : μ (closedBall p R) < ⊤) :
    ∀ᶠ ρ in 𝓝[>] 0, ∃ v, HasCurvature v (.ofMeasure μ) (ball p ρ) ∧
      Fades q (fun r w ↦ v (zoom p r w) - cut p ρ μ r - μ.real {p} * log ‖w‖) := by
  let s r := {p}ᶜ ∩ closedBall p r
  have hs : (⋂ r, ⋂ (_ : 0 < r), s r) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    simp only [mem_iInter]
    intro a ha
    have ne : a ≠ p := (ha R hR).1
    exact (half_lt_self (dist_pos.mpr ne)).not_ge (ha _ (half_pos (dist_pos.mpr ne))).2
  have ht : Tendsto (μ ∘ s) (𝓝[>] 0) (𝓝 0) := by
    rw [← show μ (⋂ r, ⋂ (_ : 0 < r), s r) = 0 by rw [hs, measure_empty]]
    exact tendsto_measure_biInter_gt (fun _ _ ↦
      ((measurableSet_singleton _).compl.inter measurableSet_closedBall).nullMeasurableSet)
      (fun _ _ _ h ↦ inter_subset_inter_right _ (closedBall_subset_closedBall h))
      ⟨R, hR, ((measure_mono inter_subset_right).trans_lt hμ).ne⟩
  have : Tendsto (fun r ↦ q * μ.real (s r)) (𝓝[>] 0) (𝓝 0) := by
    simpa [measureReal_def] using (((ENNReal.tendsto_toReal (by simp)).comp ht).const_mul q)
  filter_upwards [this.eventually (ge_mem_nhds zero_lt_one), Ioc_mem_nhdsGT hR] with ρ h hρ
  let ν := μ.restrict (closedBall p ρ)
  have fin := (measure_mono (closedBall_subset_closedBall hρ.2)).trans_lt hμ
  have eq {t} (ht : t ⊆ ball p ρ) : ν.real t = μ.real t := by
    simp [ν, measureReal_def, Measure.restrict_apply' measurableSet_closedBall,
      inter_eq_self_of_subset_left (ht.trans ball_subset_closedBall)]
  let : IsFiniteMeasure ν := ⟨by simpa [ν] using fin⟩
  have m : q * ν.real {p}ᶜ ≤ 1 := by
    simpa [s, ν, measureReal_def, Measure.restrict_apply' measurableSet_closedBall] using h
  obtain ⟨v,hv,hc⟩ := positive hq m (isCompact_closedBall p ρ) (by
    simp [ν, Measure.restrict_apply' measurableSet_closedBall])
  rw [eq (singleton_subset_iff.mpr (mem_ball_self hρ.1))] at hc
  refine ⟨v,(hv.mono isOpen_ball (subset_univ _)).congr_eval ?_ ?_,hc⟩
  · exact .ofMeasure (fun _ _ h ↦ (measure_mono (h.trans ball_subset_closedBall)).trans_lt fin)
  · intro _ _ _ h
    simpa using eq h

variable {μ : Mass} {f : ℂ → ℝ} {s : Set ℂ} {L : ℝ}

/-- Zoomed error at a point in a potential of signed curvature. -/
lemma error_fades (hf : HasCurvature f μ s) (hp : p ∈ s) (hq : 0 < q) :
    ∀ᶠ ρ in 𝓝[>] 0, ∃ b, Fades q (fun r w ↦
      f (zoom p r w) - (b + cut p ρ μ.pos r - cut p ρ μ.neg r) - μ.eval {p} * log ‖w‖) := by
  obtain ⟨R,hR,hs⟩ := nhds_basis_closedBall.mem_iff.mp (hf.isOpen.mem_nhds hp)
  have hq' : 0 < 2 * (2 * q) := by positivity
  have pos := positive_local hq' hR (hf.finite.pos (isCompact_closedBall p R) hs)
  have neg := positive_local hq' hR (hf.finite.neg (isCompact_closedBall p R) hs)
  filter_upwards [Ioc_mem_nhdsGT hR, pos, neg] with ρ hr hv hu
  obtain ⟨hρ,hρR⟩ := hr
  obtain ⟨v,hv,hb⟩ := hv
  obtain ⟨u,hu,hc⟩ := hu
  have hs' := ball_subset_closedBall.trans ((closedBall_subset_closedBall hρR).trans hs)
  have hvu := hv.sub hu
  rw [show Mass.ofMeasure μ.pos - Mass.ofMeasure μ.neg = μ by ext <;> simp] at hvu
  have hh : HasHarmonicRep (f - (v - u)) (ball p ρ) := by
    apply ((hf.mono isOpen_ball hs').sub hvu).hasHarmonicRep
    intro z r _ h
    have m := hf.finite.total (isCompact_closedBall z r) (h.trans hs')
    rw [Mass.eval_sub m m, sub_self]
  obtain ⟨g,hg,he⟩ := hh
  refine ⟨g p, ?_⟩
  refine ((Fades.continuous (2*q) (ball_mem_nhds p hρ) hg.continuousOn).add (hb.sub hc)).congr ?_
  filter_upwards [Ioc_mem_nhdsGT hρ] with r hr
  filter_upwards [ae_zoom p hr.1 (P := fun z ↦ (f - (v-u)) z = g z)
    (he.mono (ball_subset_ball hr.2))] with w hw
  rw [Mass.eval, ← hw, Pi.sub_apply, Pi.sub_apply]
  ring

/-- Consequence also used for polar removal. -/
lemma cut_limit (hf : HasCurvature f μ s) (hp : p ∈ s) (ha : Tendsto f (ap p) (𝓝 L)) :
    ∀ᶠ ρ in 𝓝[>] 0, ∃ A : ℝ,
      Tendsto (fun r ↦ cut p ρ μ.pos r - cut p ρ μ.neg r) (𝓝[>] 0) (𝓝 A) := by
  filter_upwards [error_fades hf hp zero_lt_one] with ρ h
  obtain ⟨b,hc⟩ := h
  refine ⟨L-b, ?_⟩
  have hl := (identify (zoom_inMeasure ha) (hc.inMeasure zero_lt_one)).2
  exact (hl.sub_const b).congr (fun _ ↦ by ring)

lemma main (hf : HasCurvature f μ s) (hp : p ∈ s) (ha : Tendsto f (ap p) (𝓝 L))
    (hq : 0 < q) : μ.eval {p} = 0 ∧ Fades q (fun r w ↦ f (zoom p r w) - L) := by
  have hq' : 0 < 2*q := by positivity
  obtain ⟨ρ,b,hc⟩ := (error_fades hf hp hq').exists
  let c r := b + cut p ρ μ.pos r - cut p ρ μ.neg r
  change Fades _ (fun r w ↦ _ - c r - _) at hc
  obtain ⟨hz,hl⟩ := identify (zoom_inMeasure ha) (hc.inMeasure hq')
  have h : Tendsto (fun r ↦ c r - L) (𝓝[>] 0) (𝓝 0) := by simpa using hl.sub_const L
  have he : Fades (2*q) (fun r _ ↦ c r - L) := by
    refine .of_uniform _ (.of_forall fun _ ↦ aemeasurable_const) ?_
    intro S hS
    filter_upwards [h hS] with r hr
    exact fun _ _ ↦ hr
  exact ⟨hz, (hc.add he).congr (.of_forall fun _ ↦ .of_forall fun _ ↦ by rw [hz]; ring)⟩

end ExpLocal

theorem exp_mean_proof {f : ℂ → ℝ} {μ : Mass} {s : Set ℂ}
    (hf : HasCurvature f μ s) {p : ℂ} (hp : p ∈ s) {L : ℝ}
    (ha : Tendsto f (ap p) (𝓝 L)) :
    μ.eval {p} = 0 ∧ ∀ q : ℝ, 0 < q →
      (∀ᶠ r in 𝓝[>] 0, IntegrableOn (fun z ↦ exp (q * |f z - L|) - 1) (ball p r)) ∧
      Tendsto (fun r ↦ (∫ z in ball p r, exp (q * |f z - L|) - 1) / (π * r ^ 2))
        (𝓝[>] 0) (𝓝 0) :=
  ⟨(ExpLocal.main hf hp ha zero_lt_one).1,
    fun _ hq ↦ (ExpLocal.main hf hp ha hq).2.output hq⟩

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer
