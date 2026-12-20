module

public import OAI.NumberTheory.BSD.C02.Courier.Cart
public import OAI.NumberTheory.RankCircuits.Momentum.Defs
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section
open OAI.NumberTheory.RankCircuits Momentum Scene MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.C02.Plane

/-- Vertical-frequency density `dr / r²`, both signs. -/
def rayPdf (r : ℝ) : ℝ := 1 / r^2

def rayLaw : Measure ℝ := volume.withDensity fun r => ENNReal.ofReal (rayPdf r)

/-- Transverse density in coordinates `z = |r|*y`. -/
def tiltPdf (y : ℝ) : ℝ := 1 / (2 * (√(1 + y^2))^3)

def tiltLaw : Measure ℝ := volume.withDensity fun y => ENNReal.ofReal (tiltPdf y)

@[fun_prop] theorem measurable_rayPdf : Measurable rayPdf := by unfold rayPdf; fun_prop

@[fun_prop] theorem continuous_tiltPdf : Continuous tiltPdf := by
  unfold tiltPdf
  fun_prop (disch := intro; positivity)

theorem rayPdf_nonneg (r : ℝ) : 0 ≤ rayPdf r := by unfold rayPdf; positivity

theorem tiltPdf_pos (y : ℝ) : 0 < tiltPdf y := by unfold tiltPdf; positivity

@[simp] theorem rayPdf_neg (r : ℝ) : rayPdf (-r) = rayPdf r := by simp [rayPdf]

@[simp] theorem tiltPdf_neg (y : ℝ) : tiltPdf (-y) = tiltPdf y := by simp [tiltPdf]

instance : NullSingletonClass rayLaw := by unfold rayLaw; infer_instance
instance : NullSingletonClass tiltLaw := by unfold tiltLaw; infer_instance
instance : SigmaFinite rayLaw := SigmaFinite.withDensity _

variable {a b c : ℝ}

theorem setIntegral_rayLaw {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    ∫ r in s, f r ∂rayLaw = ∫ r in s, rayPdf r * f r := by
  rw [rayLaw, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hs]
  simp [ENNReal.toReal_ofReal (rayPdf_nonneg _)]

theorem setIntegral_tiltLaw {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    ∫ y in s, f y ∂tiltLaw = ∫ y in s, tiltPdf y * f y := by
  rw [tiltLaw, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hs]
  simp [ENNReal.toReal_ofReal (tiltPdf_pos _).le]

theorem rayLaw_real_Ioi (ha : 0 < a) : rayLaw.real (Ioi a) = 1 / a := by
  rw [← mul_one (rayLaw.real _), ← smul_eq_mul, ← setIntegral_const, setIntegral_rayLaw measurableSet_Ioi]
  simp only [mul_one]
  have der x (hx : 0 < x) : HasDerivAt (fun x => -x⁻¹) (rayPdf x) x := by
    simpa [rayPdf, neg_div] using! ((hasDerivAt_id x).inv hx.ne').neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (der a ha).continuousAt.continuousWithinAt
    (fun x hx => der x (ha.trans hx)) (fun x _ => rayPdf_nonneg x)
    tendsto_inv_atTop_zero.neg]
  simp

theorem rayLaw_Ioi_lt_top (ha : 0 < a) : rayLaw (Ioi a) < ∞ := by
  have h : 0 < rayLaw.real (Ioi a) := rayLaw_real_Ioi ha ▸ one_div_pos.mpr ha
  exact (ENNReal.toReal_pos_iff.mp h).2

theorem rayLaw_Ioo_lt_top (ha : 0 < a) : rayLaw (Ioo a b) < ∞ :=
  lt_of_le_of_lt (measure_mono Ioo_subset_Ioi_self) (rayLaw_Ioi_lt_top ha)

theorem rayLaw_real_Ioo (ha : 0 < a) (hab : a ≤ b) :
    rayLaw.real (Ioo a b) = 1/a - 1/b := by
  rw [measureReal_congr Ioo_ae_eq_Ioc, ← Ioi_sdiff_Ioi,
    measureReal_sdiff (Ioi_subset_Ioi hab) measurableSet_Ioi (rayLaw_Ioi_lt_top ha).ne,
    rayLaw_real_Ioi ha, rayLaw_real_Ioi (ha.trans_le hab)]

theorem rayLaw_setIntegral_id (ha : 0 < a) (hab : a ≤ b) :
    ∫ r in Ioo a b, r ∂rayLaw = log (b/a) := by
  have : ∀ r, rayPdf r * r = 1/r := by
    intro r; by_cases hr : r = 0
    · simp [hr]
    · unfold rayPdf; field_simp
  rw [setIntegral_rayLaw measurableSet_Ioo]
  simp only [this]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  exact integral_one_div (by rw [uIcc_of_le hab]; exact fun h => ha.not_ge h.1)

private theorem lintegral_subst (hc : c ≠ 0) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ x, ENNReal.ofReal |c| * f (c*x) := by
  rw [lintegral_const_mul _ (by fun_prop), ← lintegral_map (g:= (c*·)) hf (by fun_prop),
    map_volume_mul_left hc, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hc]
  simp

private theorem scale (hc : c ≠ 0) {p : ℝ → ℝ} (hp : Measurable p) (ha : 0 ≤ a)
    (h : ∀ x, a * (|c| * p (c*x)) = p x) :
    let μ := volume.withDensity fun x => ENNReal.ofReal (p x)
    μ.map (c * ·) = ENNReal.ofReal a • μ := by
  apply (Measure.ext_iff_lintegral _).mpr
  intro f hf
  rw [lintegral_map hf (by fun_prop), lintegral_smul_measure, smul_eq_mul,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  conv => rhs; rw [lintegral_subst hc (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  congr 1; ext x
  simp only [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul ha]
  rw [← ENNReal.ofReal_mul (mul_nonneg ha (abs_nonneg _)), mul_assoc, h]

theorem rayLaw_map_mul (hc : c ≠ 0) :
    rayLaw.map (c * ·) = ENNReal.ofReal |c| • rayLaw := by
  apply scale hc measurable_rayPdf (abs_nonneg c)
  intro r
  unfold rayPdf
  rw [← mul_assoc, abs_mul_abs_self, ← sq, mul_pow]
  field_simp

theorem rayLaw_map_neg : rayLaw.map (- ·) = rayLaw := by
  simpa using rayLaw_map_mul (c := -1) (by norm_num)

theorem tiltLaw_map_neg : tiltLaw.map (- ·) = tiltLaw := by
  simpa [tiltLaw] using scale (c := -1) (by norm_num) continuous_tiltPdf.measurable
    zero_le_one (by simp)

-- Tilt half-line formulas from explicit primitives.
private theorem tendsto_root : Tendsto (fun x : ℝ => √(1+x^2) / x) atTop (𝓝 1) := by
  have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).add_const 1
  norm_num at h
  convert h.sqrt.congr' ?_
  · simp
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [show (x^2)⁻¹ + 1 = (1+x^2)/x^2 by field_simp, sqrt_div (by positivity), sqrt_sq hx.le]

private theorem der_root (x : ℝ) :
    HasDerivAt (fun x => √(1+x^2)) (x / √(1+x^2)) x := by
  convert! (((hasDerivAt_id' x).fun_pow 2).const_add 1).sqrt (by positivity) using 1
  norm_num; ring

private theorem der_half (x : ℝ) :
    HasDerivAt (fun x => x / √(1+x^2) / 2) (tiltPdf x) x := by
  convert! ((hasDerivAt_id' x).div (der_root x) (by positivity)).div_const 2 using 1
  unfold tiltPdf; field_simp
  rw [sq_sqrt (by positivity)]
  ring

theorem tiltLaw_real_Ioi (a : ℝ) :
    tiltLaw.real (Ioi a) = 1/2 - a / √(1+a^2) / 2 := by
  rw [← mul_one (tiltLaw.real _), ← smul_eq_mul, ← setIntegral_const,
    setIntegral_tiltLaw measurableSet_Ioi]
  simp only [mul_one]
  apply integral_Ioi_of_hasDerivAt_of_nonneg
    (der_half a).continuousAt.continuousWithinAt (fun x _ => der_half x)
    (fun x _ => (tiltPdf_pos x).le)
  apply Tendsto.div_const
  simpa using tendsto_root.inv₀ one_ne_zero

private theorem split :
    tiltLaw = (tiltLaw.restrict (Ioi 0)) + (tiltLaw.restrict (Ioi 0)).map (- ·) := by
  nth_rw 1 [← Measure.restrict_add_restrict_compl (μ := tiltLaw)
    (s := Ioi 0) measurableSet_Ioi]
  congr 1
  rw [compl_Ioi, Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
  nth_rw 1 [← tiltLaw_map_neg]
  rw [Measure.restrict_map measurable_neg measurableSet_Iio]
  simp

theorem tiltLaw_real_pos : tiltLaw.real (Ioi 0) = 1/2 := by simp [tiltLaw_real_Ioi]

instance : IsProbabilityMeasure tiltLaw := by
  constructor
  rw [split, Measure.add_apply, Measure.map_apply measurable_neg MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have h : 0 < tiltLaw.real (Ioi 0) := by rw [tiltLaw_real_pos]; norm_num
  rw [← ofReal_measureReal (ENNReal.toReal_pos_iff.mp h).2.ne, tiltLaw_real_pos,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num

theorem tiltLaw_setIntegral_id :
    ∫ y in Ioi (0:ℝ), y ∂tiltLaw = 1/2 := by
  rw [setIntegral_tiltLaw measurableSet_Ioi]
  have der (x : ℝ) :
      HasDerivAt (fun x => - (√(1+x^2))⁻¹ / 2) (tiltPdf x * x) x := by
    convert! (((der_root x).inv (by positivity)).neg.div_const 2) using 1
    unfold tiltPdf
    field_simp
  have lim : Tendsto (fun x : ℝ => (√(1+x^2))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num))))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (der 0).continuousAt.continuousWithinAt (fun x _ => der x)
    (fun x hx => mul_nonneg (tiltPdf_pos x).le (le_of_lt hx)) (lim.neg.div_const 2)]
  norm_num

theorem tiltLaw_integrable_id : Integrable (fun y => y) tiltLaw := by
  have i : Integrable (fun y => y) (tiltLaw.restrict (Ioi 0)) := by
    by_contra h
    have n := integral_undef h
    rw [tiltLaw_setIntegral_id] at n
    norm_num at n
  rw [split]
  apply i.add_measure
  exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr i.neg

theorem tiltLaw_integral_split {f : ℝ → ℝ} (hf : Integrable f tiltLaw) :
    ∫ y, f y ∂tiltLaw = ∫ y in Ioi (0:ℝ), (f y + f (-y)) ∂tiltLaw := by
  rw [split] at hf
  obtain ⟨hl, hr⟩ := integrable_add_measure.mp hf
  nth_rw 1 [split]
  rw [integral_add_measure hl hr, integral_map (by fun_prop) hr.aestronglyMeasurable,
    integral_add (g := fun x => f (-x)) hl (hr.comp_aemeasurable (by fun_prop))]

theorem tiltLaw_integral_abs : ∫ y, |y| ∂tiltLaw = 1 := by
  rw [tiltLaw_integral_split tiltLaw_integrable_id.abs, setIntegral_congr_fun
      (g := fun y => 2*y) measurableSet_Ioi, integral_const_mul, tiltLaw_setIntegral_id]
  · norm_num
  · intro y (hy : 0 < y); simp [abs_of_pos hy, two_mul]

/-! ### Gaussian mixture -/

private theorem gaussian :
    stdGaussian Plane =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (WithLp.toLp 2) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_stdGaussian, charFun_prod, charFun_gaussianReal, charFun_gaussianReal,
    ← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_pow, WithLp.prod_norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, WithLp.fst, WithLp.snd]
  push_cast
  ring

private def pdf (t r : ℝ) : ℝ :=
  t / (2*π) * exp (-(r^2*t^2)/(4*π))

private theorem pdf_nonneg {t : ℝ} (ht : 0 < t) (r : ℝ) : 0 ≤ pdf t r := by
  unfold pdf
  positivity

private theorem scaled {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (scaleInv t * x) ∂gaussianReal 0 1 =
    ∫⁻ r, ENNReal.ofReal (pdf t r) * f r := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have hs : 0 < scaleInv t := by unfold scaleInv; positivity
  rw [lintegral_subst (inv_pos.mpr hs).ne' (by fun_prop)]
  congr 1; ext r
  rw [Pi.mul_apply, mul_inv_cancel_left₀ hs.ne', gaussianPDF, ← mul_assoc,
      ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (inv_pos.mpr hs)]
  congr 2
  simp only [pdf, scaleInv, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, ← mul_assoc]
  congr 1
  · field_simp; rw [sq_sqrt (by positivity)]
  · congr 1; field_simp; rw [sq_sqrt (by positivity)]; ring

private theorem scaled_plane {t : ℝ} (ht : 0 < t)
    {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f (scaleInv t • q) ∂stdGaussian Plane =
    ∫⁻ r, ∫⁻ z, ENNReal.ofReal (pdf t r * pdf t z) * f (xy r z) := by
  rw [gaussian, lintegral_map (by fun_prop) (by fun_prop), lintegral_prod _ (by fun_prop)]
  change ∫⁻ r, ∫⁻ z, f (xy (scaleInv t*r) (scaleInv t*z)) ∂_ ∂_ = _
  rw [scaled ht (f := fun r => ∫⁻ z, f (xy r (scaleInv t*z)) ∂gaussianReal 0 1) (by fun_prop)]
  congr 1; ext r
  rw [scaled ht (f := fun z => f (xy r z)) (by fun_prop),
    ← lintegral_const_mul _ (by unfold pdf; fun_prop)]
  simp [ENNReal.ofReal_mul (pdf_nonneg ht r), mul_assoc]

private theorem gaussMoment (hb : 0 < b) :
    ∫ t in Ioi (0:ℝ), t^2 * exp (-b*t^2) = √(π/b) / (4*b) := by
  have der (t : ℝ) :
      HasDerivAt (fun t => t * exp (-b*t^2))
        (exp (-b*t^2) - 2*b*(t^2 * exp (-b*t^2))) t := by
    convert! (hasDerivAt_id' t).mul (((hasDerivAt_id' t).fun_pow 2).const_mul (-b)).exp using 1
    norm_num; ring
  have i : Integrable (fun t => t^2 * exp (-b*t^2)) := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  have lim : Tendsto (fun t => t * exp (-b*t^2)) atTop (𝓝 0) := by
    simpa using (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb 1).tendsto_zero_of_tendsto
      (show Tendsto _ atTop (𝓝 0) by
        simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (1/2) (by norm_num))
  have j := (integrable_exp_neg_mul_sq hb).integrableOn (s := Ioi 0)
  have k := (i.const_mul (2*b)).integrableOn (s := Ioi 0)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (der 0).continuousAt.continuousWithinAt (fun t _ => der t) (j.sub k) lim
  rw [integral_sub j k, integral_gaussian_Ioi, integral_const_mul] at h
  cash only [hb, h]

private def planePdf (r z : ℝ) : ℝ := 1 / (2 * (√(r^2+z^2))^3)

private theorem mix_pdf {r : ℝ} (hr : r ≠ 0) (z : ℝ) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (pdf t r * pdf t z)) =
    ENNReal.ofReal (planePdf r z) := by
  have val : ∫ t in Ioi (0:ℝ), pdf t r * pdf t z = planePdf r z := by
    let b := (r^2+z^2)/(4*π)
    have hb : 0 < b := by unfold b; positivity
    have e t : pdf t r * pdf t z = (1/(2*π)^2) * (t^2 * exp (-b*t^2)) := by
      unfold pdf b
      rw [mul_mul_mul_comm, ← exp_add]
      ring_nf
    simp only [e]
    rw [integral_const_mul, gaussMoment hb,
      show π/b = (2*π)^2 / (r^2+z^2) by unfold b; field_simp; ring,
      sqrt_div (by positivity), sqrt_sq (by positivity)]
    unfold b planePdf
    field_simp
    rw [sq_sqrt (by positivity)]
  rw [← val, ofReal_integral_eq_lintegral_ofReal]
  · by_contra i
    rw [integral_undef i] at val
    exact (show 0 < planePdf r z by unfold planePdf; positivity).ne val
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] using fun t ht =>
      mul_nonneg (pdf_nonneg ht r) (pdf_nonneg ht z)

private theorem mix {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂Λ Plane =
    ∫⁻ r, ∫⁻ z, ENNReal.ofReal (planePdf r z) * f (xy r z) := by
  let g := ({0}ᶜ : Set Plane).indicator f
  have hg : Measurable g := hf.indicator (measurableSet_singleton _).compl
  rw [Λ, ← lintegral_indicator (measurableSet_singleton _).compl, lintegral_map hg
        (by unfold scaleInv; fun_prop), lintegral_prod_symm _ (by unfold scaleInv; fun_prop)]
  calc
    _ = ∫⁻ t in Ioi (0:ℝ), ∫⁻ r, ∫⁻ z, ENNReal.ofReal (pdf t r * pdf t z) * g (xy r z) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] using fun _ ht => scaled_plane ht hg
    _ = _ := by
      rw [lintegral_lintegral_swap (by unfold pdf; fun_prop)]
      apply lintegral_congr_ae
      filter_upwards [(show ∀ᵐ r : ℝ, r ≠ 0 by simp [ae_iff])] with r hr
      rw [lintegral_lintegral_swap (by unfold pdf; fun_prop)]
      congr 1; ext z
      rw [lintegral_mul_const _ (by unfold pdf; fun_prop), mix_pdf hr]
      have : (xy r z : Plane) ∈ ({0}ᶜ : Set Plane) := by
        intro h; exact hr (congrArg (fun p : Plane => p.fst) (show xy r z = 0 from h))
      rw [show g (xy r z) = f (xy r z) from indicator_of_mem this _]

private theorem planePdf_tilt {r : ℝ} (hr : r ≠ 0) (y : ℝ) :
    |r| * planePdf r (|r| * y) = rayPdf r * tiltPdf y := by
  unfold planePdf rayPdf tiltPdf
  rw [mul_pow, sq_abs, show r^2 + r^2*y^2 = r^2 * (1+y^2) by ring,
    sqrt_mul (sq_nonneg r), sqrt_sq_eq_abs, mul_pow]
  field_simp
  rw [sq_abs]

theorem lambda_eq :
    Λ Plane = (rayLaw.prod tiltLaw).map (fun p => xy p.1 (|p.1| * p.2)) := by
  apply (Measure.ext_iff_lintegral _).mpr
  intro f hf
  rw [mix hf, lintegral_map hf (by fun_prop), lintegral_prod _ (by fun_prop),
    rayLaw, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [(show ∀ᵐ r : ℝ, r ≠ 0 by simp [ae_iff])] with r hr
  rw [lintegral_subst (abs_ne_zero.mpr hr) (by unfold planePdf; fun_prop),
      Pi.mul_apply, tiltLaw, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
      ← lintegral_const_mul _ (by fun_prop)]
  congr 1; ext y
  rw [abs_abs, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), planePdf_tilt hr,
      ENNReal.ofReal_mul (rayPdf_nonneg _), mul_assoc, Pi.mul_apply]

theorem lambda_map_fst : (Λ Plane).map (fun q => q.fst) = rayLaw := by
  rw [lambda_eq, Measure.map_map (by fun_prop) (by fun_prop)]
  change (rayLaw.prod tiltLaw).map Prod.fst = rayLaw
  rw [Measure.map_fst_prod, measure_univ, one_smul]

theorem lambda_restrict {s : Set ℝ} (hs : MeasurableSet s) :
    (Λ Plane).restrict {q | q.fst ∈ s} =
    ((rayLaw.restrict s).prod tiltLaw).map (fun p => xy p.1 (|p.1| * p.2)) := by
  rw [lambda_eq, Measure.restrict_map (by fun_prop)
    (show MeasurableSet {q : Plane | q.fst ∈ s} from hs.preimage (f := fun q : Plane => q.fst) (by fun_prop))]
  congr 1
  simpa [show s ×ˢ (univ : Set ℝ) = {a | a.1 ∈ s} by ext; simp] using
    (Measure.prod_restrict (μ := rayLaw) (ν := tiltLaw) s univ).symm

theorem lambda_setIntegral {s : Set ℝ} (hs : MeasurableSet s)
    {f : Plane → ℝ} (hf : IntegrableOn f {q | q.fst ∈ s} (Λ Plane)) :
    ∫ q in {q : Plane | q.fst ∈ s}, f q ∂Λ Plane =
    ∫ r in s, ∫ y, f (xy r (|r| * y)) ∂tiltLaw ∂rayLaw := by
  unfold IntegrableOn at hf
  rw [lambda_restrict hs] at hf ⊢
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable]
  exact integral_prod _ (hf.comp_aemeasurable (by fun_prop))

end OAI.NumberTheory.BSD.C02.Plane
