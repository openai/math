module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Density
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Filter Real Metric Set
open scoped Topology

noncomputable section

namespace BSD.P3.Potential

namespace ExpLocal

/-- The fixed area measure on the open unit disk. -/
@[expose] def unitArea : Measure ℂ := volume.restrict (ball 0 1)

local notation "D" => unitArea

instance : IsFiniteMeasure D := ⟨by
  rw [unitArea, Measure.restrict_apply_univ]
  exact measure_ball_lt_top⟩

instance : NeZero D := ⟨fun h ↦ by
  have : 0 < D univ := by
    rw [unitArea, Measure.restrict_apply_univ]
    exact measure_ball_pos _ _ zero_lt_one
  simp [h] at this⟩

lemma ae_unit : ∀ᵐ w ∂D, ‖w‖ < 1 := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℂ)) (measurableSet_ball (x := 0)
    (ε := 1))] with w hw
  simpa using hw

/-- Affine transformation from the fixed disk to the varying one. -/
@[expose] def zoom (p : ℂ) (r : ℝ) (w : ℂ) : ℂ := p + r • w

variable {r q : ℝ}

lemma zoom_mem (p w : ℂ) (hr : 0 < r) : zoom p r w ∈ ball p r ↔ w ∈ ball 0 1 := by
  simp only [zoom, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr, sub_zero]
  simpa using (mul_lt_mul_iff_right₀ hr (b := ‖w‖) (c := 1))

lemma embed_zoom (p : ℂ) (hr : 0 < r) : MeasurableEmbedding (zoom p r) :=
  ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft p)).measurableEmbedding

lemma map_zoom (p : ℂ) (hr : 0 < r) :
    Measure.map (zoom p r) D = ENNReal.ofReal ((r ^ 2)⁻¹) • volume.restrict (ball p r) := by
  ext s hs
  rw [(embed_zoom p hr).map_apply, Measure.smul_apply, unitArea,
    Measure.restrict_apply' measurableSet_ball, Measure.restrict_apply' measurableSet_ball]
  have : ball 0 1 = zoom p r ⁻¹' ball p r := Set.ext fun w ↦ (zoom_mem p w hr).symm
  rw [this, ← preimage_inter]
  change volume ((fun w ↦ r • w) ⁻¹' ((p + ·) ⁻¹' (s ∩ ball p r))) = _
  rw [Measure.addHaar_preimage_smul _ hr.ne', measure_preimage_add,
    Complex.finrank_real_complex, abs_of_pos (by positivity), smul_eq_mul]

lemma ae_zoom (p : ℂ) (hr : 0 < r) {P : ℂ → Prop}
    (hp : ∀ᵐ z ∂(volume.restrict (ball p r)), P z) :
    ∀ᵐ w ∂D, P (zoom p r w) := by
  rw [← (embed_zoom p hr).ae_map_iff, map_zoom p hr, ae_iff, Measure.smul_apply,
    ae_iff.mp hp, smul_zero]

lemma zoom_inMeasure {f : ℂ → ℝ} {p : ℂ} {L : ℝ} (ha : Tendsto f (ap p) (𝓝 L)) :
    TendstoInMeasure D (fun r w ↦ f (zoom p r w)) (𝓝[>] 0) (fun _ ↦ L) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hmem : {z | dist (f z) L < ε} ∈ ap p := by
    rw [show {z | dist (f z) L < ε} = f ⁻¹' ball L ε from rfl, ← Filter.mem_map]
    exact ha (ball_mem_nhds L hε)
  have h := ENNReal.Tendsto.const_mul (a := D univ) (mem_ap_ball.mp hmem)
    (Or.inr (measure_ne_top _ _))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  let E := {z | ε ≤ dist (f z) L}
  change D univ * (volume (ball p r \ {z | dist (f z) L < ε}) / volume (ball p r)) =
    D (zoom p r ⁻¹' E)
  have m (s : Set ℂ) : D (zoom p r ⁻¹' s) = ENNReal.ofReal ((r ^ 2)⁻¹) *
      volume (s ∩ ball p r) := by
    rw [← (embed_zoom p hr).map_apply, map_zoom p hr, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply' measurableSet_ball]
  have : ball p r \ {z | dist (f z) L < ε} = E ∩ ball p r := by
    ext; simp [E, and_comm]
  rw [m, this, ← preimage_univ (f := zoom p r), m, univ_inter, mul_assoc,
    ENNReal.mul_div_cancel (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne]

/-! ## Errors small on the exponential scale -/

@[expose] def gauge (x : ℝ) := exp |x| - 1

lemma abs_le_gauge (x : ℝ) : |x| ≤ gauge x := le_sub_iff_add_le.mpr (add_one_le_exp _)
lemma gauge_nonneg (x : ℝ) : 0 ≤ gauge x := (abs_nonneg x).trans (abs_le_gauge x)
@[simp] lemma gauge_zero : gauge 0 = 0 := by simp [gauge]
@[simp] lemma gauge_neg (x : ℝ) : gauge (-x) = gauge x := by simp [gauge]

@[fun_prop] lemma continuous_gauge : Continuous gauge := by unfold gauge; fun_prop
@[fun_prop] lemma measurable_gauge : Measurable gauge := continuous_gauge.measurable

lemma gauge_add (q x y : ℝ) :
    gauge (q * (x + y)) ≤ gauge (2 * q * x) + gauge (2 * q * y) := by
  have mono {s t : ℝ} (h : |s| ≤ |t|) : gauge s ≤ gauge t := by unfold gauge; gcongr
  have h := abs_add_le (q*x) (q*y)
  rcases le_total |q * y| |q * x| with hxy | hxy
  · apply le_add_of_le_of_nonneg (mono ?_) (gauge_nonneg _)
    rw [mul_add, mul_assoc, abs_mul 2, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith
  · apply le_add_of_nonneg_of_le (gauge_nonneg _) (mono ?_)
    rw [mul_add, mul_assoc, abs_mul 2, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith

/-- The mean of exp |q F| − 1 on the fixed unit disk tends to zero. -/
structure Fades (q : ℝ) (F : ℝ → ℂ → ℝ) : Prop where
  meas : ∀ᶠ r in 𝓝[>] 0, AEMeasurable (F r) D
  int : ∀ᶠ r in 𝓝[>] 0, Integrable (fun w ↦ gauge (q * F r w)) D
  lim : Tendsto (fun r ↦ ∫ w, gauge (q * F r w) ∂D) (𝓝[>] 0) (𝓝 0)

namespace Fades

variable {F G : ℝ → ℂ → ℝ}

lemma of_majorant (hm : ∀ᶠ r in 𝓝[>] 0, AEMeasurable (F r) D)
    (hi : ∀ᶠ r in 𝓝[>] 0, Integrable (G r) D)
    (hl : Tendsto (fun r ↦ ∫ w, G r w ∂D) (𝓝[>] 0) (𝓝 0))
    (hb : ∀ᶠ r in 𝓝[>] 0, ∀ᵐ w ∂D, gauge (q * F r w) ≤ G r w) :
    Fades q F := by
  have i : ∀ᶠ r in 𝓝[>] 0, Integrable (fun w ↦ gauge (q * F r w)) D := by
    filter_upwards [hm,hi,hb] with r m i b
    refine i.mono' (by fun_prop) ?_
    simpa [abs_of_nonneg, gauge_nonneg] using b
  exact ⟨hm, i, squeeze_zero' (.of_forall fun r ↦ integral_nonneg fun _ ↦ gauge_nonneg _)
    (by filter_upwards [i,hi,hb] using fun _ ↦ integral_mono_ae) hl⟩

lemma add (hf : Fades (2*q) F) (hg : Fades (2*q) G) :
    Fades q (fun r w ↦ F r w + G r w) := by
  refine of_majorant (G := fun r w ↦ gauge (2*q*F r w) + gauge (2*q*G r w)) ?_ ?_ ?_
    (.of_forall fun _ ↦ .of_forall fun _ ↦ gauge_add _ _ _)
  · filter_upwards [hf.meas, hg.meas] with r f g using f.add g
  · filter_upwards [hf.int, hg.int] with r f g using f.add g
  · have h := hf.lim.add hg.lim
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [hf.int,hg.int] with r f g using (integral_add f g).symm

lemma neg (hf : Fades q F) : Fades q (fun r w ↦ -F r w) :=
  of_majorant (hf.meas.mono fun _ h ↦ h.neg) hf.int hf.lim (by simp)

lemma sub (hf : Fades (2*q) F) (hg : Fades (2*q) G) :
    Fades q (fun r w ↦ F r w - G r w) := hf.add hg.neg

lemma congr (hf : Fades q F) (h : ∀ᶠ r in 𝓝[>] 0, F r =ᵐ[D] G r) : Fades q G := by
  refine of_majorant ?_ hf.int hf.lim ?_
  · filter_upwards [hf.meas,h] with r f h using f.congr h
  · filter_upwards [h] with r h
    filter_upwards [h] with w hw using le_of_eq (by rw [hw])

lemma inMeasure (hf : Fades q F) (hq : 0 < q) : TendstoInMeasure D F (𝓝[>] 0) (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have h := hf.lim.div_const (q*ε)
  rw [zero_div] at h
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ h
  filter_upwards [hf.int] with r i
  rw [le_div_iff₀' (mul_pos hq hε)]
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun _ ↦ gauge_nonneg _) i (q*ε))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro w (hw : ε ≤ dist _ _)
  refine le_trans ?_ (abs_le_gauge _)
  rw [abs_mul, abs_of_pos hq]
  simpa using (mul_le_mul_of_nonneg_left hw hq.le)

lemma of_uniform (q : ℝ) (hm : ∀ᶠ r in 𝓝[>] 0, AEMeasurable (F r) D)
    (hu : ∀ S ∈ 𝓝 (0 : ℝ), ∀ᶠ r in 𝓝[>] 0, ∀ w, ‖w‖ < 1 → F r w ∈ S) : Fades q F := by
  let g x := gauge (q * x)
  have cg : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa [g] using (show Continuous g from by fun_prop).tendsto 0
  have b : ∀ᶠ r in 𝓝[>] 0, ∀ᵐ w ∂D, ‖g (F r w)‖ ≤ 1 := by
    filter_upwards [hu _ (cg (closedBall_mem_nhds (0:ℝ) zero_lt_one))] with r h
    exact ae_unit.mono fun w hw ↦ by simpa using h w hw
  have m : ∀ᶠ r in 𝓝[>] 0, AEStronglyMeasurable (fun w ↦ g (F r w)) D := by
    filter_upwards [hm] with r h
    fun_prop
  refine ⟨hm, ?_, ?_⟩
  · filter_upwards [b,m] with r h j using (integrable_const _).mono' j h
  · rw [← show (𝓝 (∫ _ : ℂ, (0 : ℝ) ∂D)) = 𝓝 (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence _ m b (integrable_const _) ?_
    filter_upwards [ae_unit] with w hw
    exact cg.comp (fun S hS ↦ (hu S hS).mono fun _ h ↦ h w hw)

lemma continuous (q : ℝ) {p : ℂ} {s : Set ℂ} (hp : s ∈ 𝓝 p) {f : ℂ → ℝ}
    (hf : ContinuousOn f s) : Fades q (fun r w ↦ f (zoom p r w) - f p) := by
  have hs : Tendsto (fun z ↦ f z - f p) (𝓝 p) (𝓝 0) := by
    simpa using (hf.continuousAt hp).tendsto.sub_const (f p)
  have sub {t} (ht : t ∈ 𝓝 p) : ∀ᶠ r in 𝓝[>] 0, MapsTo (zoom p r) (ball 0 1) t := by
    obtain ⟨R, hR, h⟩ := Metric.mem_nhds_iff.mp ht
    filter_upwards [Ioc_mem_nhdsGT hR] with r hr w hw
    exact h (ball_subset_ball hr.2 ((zoom_mem _ _ hr.1).mpr hw))
  refine of_uniform _ ?_ (fun S hS ↦ (sub (hs hS)).mono
    fun r h w hw ↦ h (by simpa using hw))
  filter_upwards [sub hp] with r h
  exact ((hf.comp (by unfold zoom; fun_prop) h).sub continuousOn_const).aemeasurable
    measurableSet_ball

/-- Return to the varying disk. -/
lemma output (hq : 0 < q) {p : ℂ} {f : ℂ → ℝ} {L : ℝ}
    (hf : Fades q (fun r w ↦ f (zoom p r w) - L)) :
    (∀ᶠ r in 𝓝[>] 0, IntegrableOn (fun z ↦ exp (q * |f z - L|) - 1) (ball p r)) ∧
    Tendsto (fun r ↦ (∫ z in ball p r, exp (q * |f z - L|) - 1) / (π * r ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
  have this (z) : exp (q * |f z - L|) - 1 = gauge (q * (f z - L)) := by
    rw [gauge, abs_mul, abs_of_pos hq]
  simp_rw [this]
  constructor
  · filter_upwards [self_mem_nhdsWithin, hf.int] with r (hr : 0 < r) h
    have : Integrable (fun z ↦ gauge (q * (f z - L))) (Measure.map (zoom p r) D) :=
      (embed_zoom p hr).integrable_map_iff.mpr h
    rwa [map_zoom p hr, integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top] at this
  · have h := hf.lim.div_const π
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [← (embed_zoom p hr).integral_map (fun z ↦ gauge (q * (f z - L))),
      map_zoom p hr, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    ring

end Fades

/-! ## Identifying constant limits -/

lemma ae_norm_ne (x : ℝ) : ∀ᵐ w ∂D, ‖w‖ ≠ x := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  simpa [Metric.sphere] using Measure.addHaar_sphere volume (0 : ℂ) x

/-- Suppose the zoomed values tend in measure to L, and subtracting
constants c(r) and the profile a log ‖w‖ leaves an error tending to zero
in measure. Then a = 0 and c(r) tends to L. -/
lemma identify {F : ℝ → ℂ → ℝ} {a L : ℝ} {c : ℝ → ℝ}
    (hf : TendstoInMeasure D F (𝓝[>] 0) (fun _ ↦ L))
    (he : TendstoInMeasure D (fun r w ↦ F r w - c r - a * log ‖w‖)
      (𝓝[>] 0) (fun _ ↦ 0)) : a = 0 ∧ Tendsto c (𝓝[>] 0) (𝓝 L) := by
  have hc : TendstoInMeasure D (fun r _ ↦ c r) (𝓝[>] 0) (fun w ↦ L - a * log ‖w‖) := by
    rw [tendstoInMeasure_iff_measureReal_dist] at hf he ⊢
    intro ε hε
    have h := (hf _ (half_pos hε)).add (he _ (half_pos hε))
    rw [zero_add] at h
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun r ↦ ?_) h
    refine le_trans ?_ (measureReal_union_le _ _)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro w
    simp only [_root_.Set.mem_ofPred, Real.dist_eq, mem_union]
    contrapose!
    rw [abs_lt, abs_lt, abs_lt]
    rintro ⟨⟨_,_⟩,⟨_,_⟩⟩
    constructor <;> linarith
  have ha : a = 0 := by
    obtain ⟨r, _, hr⟩ := hc.exists_seq_tendsto_ae'
    obtain ⟨w, hw, lw⟩ := ((ae_norm_ne 0).and hr).exists
    obtain ⟨v, hv, lv, hvw⟩ := ((ae_norm_ne 0).and (hr.and (ae_norm_ne ‖w‖))).exists
    have eq := sub_right_inj.mp (tendsto_nhds_unique lv lw)
    by_contra h
    exact hvw (strictMonoOn_log.injOn ((norm_nonneg v).lt_of_ne hv.symm)
      ((norm_nonneg w).lt_of_ne hw.symm) (mul_left_cancel₀ h eq))
  refine ⟨ha, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  simp only [ha, zero_mul, sub_zero, tendstoInMeasure_iff_dist] at hc
  have hpos : 0 < D univ := by simp [NeZero.ne]
  filter_upwards [(hc ε hε).eventually (gt_mem_nhds hpos)] with r hr
  by_contra! h
  change D {w | ε ≤ dist (c r) L} < D univ at hr
  simp [h] at hr

end ExpLocal

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer
