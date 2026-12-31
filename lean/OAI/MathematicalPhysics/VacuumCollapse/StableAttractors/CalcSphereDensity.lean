module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HasIntegral

/-!
# Sphere area density in stereographic charts; latitude law on S²

In our conventions there is no division by total area. We compute:

* `measurePreserving_unstereo`/`integral_unstereo`: for positive-dimensional
  spheres, the area measure in stereographic coordinates has density
  `(2/(1 + len y ^ 2))^d` where d is the sphere dimension. We apply
  change of variables in cones (as in the definition of `area`).
  The `stereoRay` parametrization mixes a radial variable r with d
  stereographic coordinates; on those last d coordinates the length factor
  in its derivative is `r * stereoFac y`, so its Jacobian is immediate.
* `area_two_real` for the circle and `area_three_real` for S², from
  Mathlib's ball volumes.
* `measurePreserving_latitude`: on S², the area measure in coordinates
  height and transverse direction is product measure. By polar coordinates
  on a stereographic chart, changing radial variable to height. Hence
  the uniform law `measurePreserving_height`/`integral_height`.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open HasIntegral.Extensions

open _root_.MeasureTheory Set
open scoped ENNReal Real

variable {d : ℕ}

/-- Scale all but the first coordinate. -/
def scaleTailL (d : ℕ) (s : ℝ) : X (d+1) →L[ℝ] X (d+1) :=
  LinearMap.toContinuousLinearMap ((X.consEquiv d).toLinearEquiv.conj
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (s • (LinearMap.id : X d →ₗ[ℝ] X d))))

lemma scaleTailL_apply (s : ℝ) (v : X (d+1)) :
    scaleTailL d s v = scaleTail s v := rfl

lemma det_scaleTailL (s : ℝ) : (scaleTailL d s).det = s ^ d := by
  let f := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (s • (LinearMap.id : X d →ₗ[ℝ] X d))
  refine (LinearMap.det_conj f (X.consEquiv d).toLinearEquiv).trans ?_
  dsimp only [f]
  rw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id,
    Module.finrank_fin_fun, one_mul, mul_one]

/-- Map from radius and stereo coordinates to ambient coordinates. -/
def stereoRay (b : Bool) (x : X (d+1)) : X (d+1) := x 0 • unstereo b (X.tail x)

variable (b : Bool)

@[fun_prop] lemma differentiable_stereoRay :
    Differentiable ℝ (stereoRay b : X (d+1) → X (d+1)) := by
  unfold stereoRay
  fun_prop

lemma fderiv_stereoRay (x v : X (d+1)) :
    fderiv ℝ (stereoRay b) x v =
      x 0 • fderiv ℝ (unstereo b) (X.tail x) (X.tail v) +
      v 0 • unstereo b (X.tail x) := by
  have h₂ := (differentiable_unstereo b _).hasFDerivAt.comp x (X.tailL d).hasFDerivAt
  exact DFunLike.congr_fun ((hasFDerivAt_apply 0 x).smul h₂).fderiv v

lemma len_fderiv_stereoRay (x v : X (d+1)) :
    len (fderiv ℝ (stereoRay b) x v) =
      len (scaleTail (x 0 * stereoFac (X.tail x)) v) := by
  apply (sq_eq_sq₀ (len_nonneg _) (len_nonneg _)).mp
  rw [fderiv_stereoRay, len_add_sq, smul_dotProduct, dotProduct_smul, dotProduct_comm,
    fderiv_unstereo_tan, smul_zero, smul_zero, mul_zero, add_zero, X.len_sq_tail (scaleTail _ v),
    scaleTail_head, scaleTail_tail]
  simp only [len_smul, len_fderiv_unstereo,
    len_of_mem_shell (unstereo_mem b (X.tail x)).1, mul_one, mul_pow, sq_abs]
  rw [add_comm, mul_assoc]

lemma abs_det_stereoRay {x : X (d+1)} (hx : 0 < x 0) :
    |(fderiv ℝ (stereoRay b) x).det| = (x 0 * stereoFac (X.tail x)) ^ d := by
  let s := x 0 * stereoFac (X.tail x)
  have hs : 0 < s := mul_pos hx (stereoFac_pos _)
  let U := fderiv ℝ (stereoRay b) x
  let V := scaleTailL d s⁻¹
  have h := abs_det_of_len (U.comp V) (fun v => by
    rw [ContinuousLinearMap.comp_apply, len_fderiv_stereoRay, scaleTailL_apply, scaleTail,
      scaleTail_head, scaleTail_tail, smul_inv_smul₀ hs.ne', X.cons_tail])
  have hd : (U.comp V).det = U.det * V.det :=
    LinearMap.det_comp U.toLinearMap V.toLinearMap
  rw [hd, det_scaleTailL, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hs) _), inv_pow,
    ← div_eq_mul_inv, div_eq_one_iff_eq (pow_pos hs _).ne'] at h
  exact h

lemma len_stereoRay {x : X (d+1)} (hx : 0 < x 0) :
    len (stereoRay b x) = x 0 := by
  rw [stereoRay, len_smul, len_of_mem_shell (unstereo_mem _ _).1, abs_of_pos hx, mul_one]

lemma ang_stereoRay {x : X (d+1)} (hx : 0 < x 0) :
    ang (stereoRay b x) = unstereo b (X.tail x) := by
  rw [stereoRay, ang_smul hx, ang_of_mem (unstereo_mem _ _).1]

lemma injOn_stereoRay : InjOn (stereoRay b) {x : X (d+1) | 0 < x 0} := by
  intro x hx y hy he
  apply X.ext_tail
  · rw [← len_stereoRay b hx, ← len_stereoRay b hy, he]
  · have h := congrArg (stereo b) (congrArg ang he)
    rwa [ang_stereoRay _ hx, ang_stereoRay _ hy, stereo_unstereo, stereo_unstereo] at h

private lemma stereoRay_image (s : Set (X d)) :
    stereoRay b '' {x | x 0 ∈ Ioo 0 1 ∧ X.tail x ∈ s} =
      ang ⁻¹' (unstereo b '' s) ∩ {x | 0 < len x ∧ len x < 1} := by
  ext x
  constructor
  · rintro ⟨z, ⟨hz, hzs⟩, rfl⟩
    exact ⟨⟨_, hzs, (ang_stereoRay b hz.1).symm⟩, by
      simpa only [mem_ofPred_eq, mem_Ioo, len_stereoRay b hz.1] using hz⟩
  · rintro ⟨⟨y, hy, he⟩, hx⟩
    refine ⟨X.cons (len x) y, ?_, ?_⟩
    · simpa using And.intro hx hy
    · simp [stereoRay, he]

lemma measurableEmbedding_unstereo :
    MeasurableEmbedding (unstereo b : X d → X (d+1)) :=
  (continuous_unstereo b).measurableEmbedding
    (Function.LeftInverse.injective (stereo_unstereo b))

@[fun_prop] lemma continuous_stereoFac :
    Continuous (stereoFac : X d → ℝ) := differentiable_stereoFac.continuous

lemma area_unstereo {s : Set (X d)} (hs : MeasurableSet s) :
    area (d+1) (unstereo b '' s) =
      ∫⁻ y in s, ENNReal.ofReal (stereoFac y ^ d) := by
  let D := {x : X (d+1) | x 0 ∈ Ioo 0 1 ∧ X.tail x ∈ s}
  have hD : MeasurableSet D :=
    ((measurable_pi_apply (0 : Fin (d+1))) measurableSet_Ioo).inter
      (X.continuous_tail.measurable hs)
  have hd (x) (_ : x ∈ D) := (differentiable_stereoRay b x).hasFDerivAt.hasFDerivWithinAt (s := D)
  rw [area_apply ((measurableEmbedding_unstereo b).measurableSet_image' hs),
    ← stereoRay_image,
    ← lintegral_abs_det_fderiv_eq_addHaar_image volume hD hd
      ((injOn_stereoRay b).mono (fun _ h => h.1.1)),
    ← (volume_cons d).setLIntegral_comp_preimage_emb (measurableEmbedding_cons d)]
  have hs' : (fun p => X.cons p.1 p.2) ⁻¹' D = Ioo 0 1 ×ˢ s := by
    ext; simp [D]
  rw [hs']
  have hf : Measurable (fun r : ℝ => ENNReal.ofReal (r^d)) := by fun_prop
  have hg : Measurable (fun y : X d => ENNReal.ofReal (stereoFac y ^ d)) := by fun_prop
  have he (p : ℝ × X d) (hp : p ∈ Ioo 0 1 ×ˢ s) :
      ENNReal.ofReal |(fderiv ℝ (stereoRay b) (X.cons p.1 p.2)).det| =
        ENNReal.ofReal (p.1^d) * ENNReal.ofReal (stereoFac p.2 ^ d) := by
    rw [abs_det_stereoRay _ (by rw [X.cons_zero]; exact hp.1.1),
      X.cons_zero, X.tail_cons, mul_pow, ENNReal.ofReal_mul (pow_nonneg hp.1.1.le _)]
  have hnorm : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ d) =
      ((d+1 : ℕ) : ℝ≥0∞)⁻¹ := by
    have h := radVol_Iio (Nat.succ_pos d) (r := 1) zero_le_one
    rwa [radVol, withDensity_apply _ measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio,
      Nat.succ_sub_one, one_pow, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast] at h
  rw [setLIntegral_congr_fun (measurableSet_Ioo.prod hs) he, ← Measure.prod_restrict,
    lintegral_prod_mul hf.aemeasurable hg.aemeasurable,
    hnorm, ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]

/-- Area density measure on the stereographic plane. -/
def stereoVol (d : ℕ) : Measure (X d) :=
  volume.withDensity (fun y => ENNReal.ofReal (stereoFac y ^ d))

lemma measurePreserving_unstereo_restrict :
    MeasurePreserving (unstereo b) (stereoVol d)
      ((area (d+1)).restrict (stereoDom b)) := by
  refine ⟨(continuous_unstereo b).measurable, ?_⟩
  have hr : range (unstereo b : X d → X (d+1)) = stereoDom b :=
    Subset.antisymm (range_subset_iff.mpr (unstereo_mem b))
      (fun _ hx => ⟨_, unstereo_stereo hx⟩)
  ext s hs
  have hm := (continuous_unstereo b).measurable hs
  rw [(measurableEmbedding_unstereo b).map_apply,
    stereoVol, withDensity_apply _ hm, Measure.restrict_apply hs,
    ← area_unstereo b hm, image_preimage_eq_inter_range, hr]

lemma measurePreserving_unstereo (hd : 0 < d) :
    MeasurePreserving (unstereo b) (stereoVol d) (area (d+1)) := by
  have hs : ∀ᵐ x ∂(area (d+1)), x ∈ stereoDom b :=
    (ae_area _).and (measure_eq_zero_iff_ae_notMem.mp (area_singleton (Nat.succ_le_succ hd) _))
  simpa only [Measure.restrict_eq_self_of_ae_mem hs] using
    measurePreserving_unstereo_restrict (d := d) b

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma integral_stereoVol (f : X d → E) :
    ∫ y, f y ∂(stereoVol d) = ∫ y, stereoFac y ^ d • f y := by
  rw [stereoVol, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
    dsimp only
    rw [ENNReal.toReal_ofReal (pow_nonneg (stereoFac_pos y).le _)])

lemma integral_unstereo (hd : 0 < d) (f : X (d+1) → E) :
    ∫ x, f x ∂(area (d+1)) = ∫ y, stereoFac y ^ d • f (unstereo b y) := by
  rw [← (measurePreserving_unstereo b hd).integral_comp (measurableEmbedding_unstereo b),
    integral_stereoVol]

/-! ## Total area in ambient dimensions 2 and 3 -/

private lemma total_area (hd : 0 < d) :
    area d univ = d * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [area_apply MeasurableSet.univ, preimage_univ, univ_inter]
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h : MeasurePreserving (toEuclid (ι := Fin d)) :=
    PiLp.volume_preserving_toLp _
  rw [← h.measure_preimage measurableSet_ball.nullMeasurableSet]
  congr 1
  apply measure_congr
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0)] with x hx
  exact propext ((and_iff_right (len_pos.mpr hx)).trans (by
    rw [Set.mem_preimage, mem_ball_zero_iff, norm_toEuclid]))

lemma area_two_univ : area 2 univ = ENNReal.ofReal (2 * π) := by
  rw [total_area (by decide), EuclideanSpace.volume_ball_fin_two,
    ENNReal.ofReal_mul (by norm_num)]
  norm_num

lemma area_three_univ : area 3 univ = ENNReal.ofReal (4 * π) := by
  rw [total_area (by decide), EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_one, one_pow, one_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  push_cast
  ring

lemma area_two_real : (area 2).real univ = 2 * π := by
  rw [Measure.real, area_two_univ, ENNReal.toReal_ofReal (by positivity)]

lemma area_three_real : (area 3).real univ = 4 * π := by
  rw [Measure.real, area_three_univ, ENNReal.toReal_ofReal (by positivity)]

/-! ## Latitude law on S² -/

/-- For |z| ≤ 1 and ω unit, unit vector of height z with transverse part
a nonnegative multiple of ω. -/
def latitude (z : ℝ) (ω : X 2) : X 3 := X.cons z (√(1-z^2) • ω)

@[simp] lemma latitude_head (z : ℝ) (ω : X 2) : latitude z ω 0 = z :=
  X.cons_zero _ _

@[fun_prop] lemma continuous_latitude :
    Continuous (fun p : ℝ × X 2 => latitude p.1 p.2) := by unfold latitude; fun_prop

lemma latitude_mem {z : ℝ} {ω : X 2} (hz : z ∈ Icc (-1) 1) (hω : ω ∈ shell 2) :
    latitude z ω ∈ shell 3 := by
  have hn : 0 ≤ 1 - z ^ 2 := by
    rw [sub_nonneg, ← one_pow 2, sq_le_sq, abs_one]
    exact abs_le.mpr hz
  rw [mem_shell, ← sq_eq_sq₀ (len_nonneg _) zero_le_one, latitude,
    X.len_sq_cons, len_smul, len_of_mem_shell hω, mul_one, sq_abs,
    Real.sq_sqrt hn, add_sub_cancel, one_pow]

namespace LatitudeAux

private def f (r : ℝ) := 2 / (1 + r^2)

private def z (r : ℝ) := 1 - f r

private lemma z_deriv (r : ℝ) : HasDerivAt z (r * f r ^ 2) r := by
  have hp : 0 < 1 + r^2 := by positivity
  have h := (hasDerivAt_const r (2 : ℝ)).div ((hasDerivAt_pow 2 r).const_add 1) hp.ne'
  convert! h.const_sub 1 using 1
  unfold f
  rw [div_pow]
  ring

private lemma z_image : z '' (Ioi 0) = Ioo (-1) 1 := by
  ext t
  constructor
  · rintro ⟨r, (hr : 0 < r), rfl⟩
    have hp : 0 < f r := by unfold f; positivity
    have h2 : f r < 2 := by
      rw [f, div_lt_iff₀ (by positivity)]
      linarith only [pow_pos hr 2]
    exact ⟨by unfold z; linarith only [h2], sub_lt_self _ hp⟩
  · rintro ⟨ht, ht'⟩
    have hp : 0 < 1 - t := sub_pos.mpr ht'
    have hq : 0 < 2 / (1 - t) - 1 := by
      rw [sub_pos, lt_div_iff₀ hp, one_mul]
      linarith only [ht]
    exact ⟨_, Real.sqrt_pos.mpr hq, by
      rw [z, f, Real.sq_sqrt hq.le, add_sub_cancel, div_div_cancel₀ (by norm_num),
        sub_sub_cancel]⟩

private lemma z_inj : InjOn z (Ioi 0) := by
  refine (strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x _ => (z_deriv x).continuousAt.continuousWithinAt) ?_).injOn
  intro x hx
  rw [(z_deriv x).deriv]
  exact mul_pos (interior_subset hx) (by unfold f; positivity)

private lemma fac_eq {ω : X 2} (hω : ω ∈ shell 2) (r : ℝ) :
    stereoFac (r • ω) = f r := by
  rw [stereoFac, len_smul, len_of_mem_shell hω, mul_one, sq_abs, f]

private lemma latitude_z {ω : X 2} (hω : ω ∈ shell 2) {r : ℝ} (hr : 0 < r) :
    latitude (z r) ω = unstereo true (r • ω) := by
  have h₁ : f r * (1 + r^2) = 2 := div_mul_cancel₀ _ (by positivity)
  have h₂ : 1 - z r ^ 2 = (f r * r)^2 := by
    unfold z
    linear_combination -(f r) * h₁
  rw [latitude, unstereo_eq, fac_eq hω, poleSign_true, one_mul, h₂,
    Real.sqrt_sq (by unfold f; positivity), smul_smul]
  rfl

end LatitudeAux

open LatitudeAux

lemma lintegral_polar (hd : 0 < d) {g : X d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r^(d-1)) * ∫⁻ ω, g (r • ω) ∂(area d) := by
  have hm : Measurable (fun p : ℝ × X d => g (p.1 • p.2)) := by fun_prop
  rw [← (measurePreserving_unpolar hd).lintegral_comp hg, lintegral_prod _ hm.aemeasurable,
    radVol, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm.lintegral_prod_right']
  rfl

lemma lintegral_unstereo (hd : 0 < d) {g : X (d+1) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(area (d+1)) =
      ∫⁻ y, ENNReal.ofReal (stereoFac y ^ d) * g (unstereo b y) := by
  rw [← (measurePreserving_unstereo b hd).lintegral_comp hg,
    stereoVol, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (by fun_prop)]
  rfl

lemma measurePreserving_latitude :
    MeasurePreserving (fun p => latitude p.1 p.2)
      ((volume.restrict (Ioo (-1) 1)).prod (area 2)) (area 3) := by
  have hm := continuous_latitude.measurable
  refine ⟨hm, (Measure.ext_iff_lintegral _).mpr ?_⟩
  intro g hg
  have hg₁ : Measurable (fun p : ℝ × X 2 => g (latitude p.1 p.2)) := hg.comp hm
  have hg₂ : Measurable (fun y : X 2 =>
      ENNReal.ofReal (stereoFac y ^ 2) * g (unstereo true y)) := by fun_prop
  rw [lintegral_map hg hm, lintegral_prod _ hg₁.aemeasurable,
    ← z_image, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun x _ => (z_deriv x).hasDerivWithinAt) z_inj,
    lintegral_unstereo true (d := 2) (by decide) hg, lintegral_polar (by decide) hg₂]
  refine setLIntegral_congr_fun measurableSet_Ioi ?_
  intro r (hr : 0 < r)
  dsimp only [Nat.reduceSub]
  rw [pow_one, abs_of_nonneg (mul_nonneg hr.le (sq_nonneg _)),
    ENNReal.ofReal_mul hr.le, mul_assoc,
    ← lintegral_const_mul _ (by fun_prop)]
  congr 1
  refine lintegral_congr_ae ((ae_area 2).mono ?_)
  intro ω hω
  dsimp only
  rw [latitude_z hω hr, fac_eq hω]

lemma integral_latitude {g : X 3 → E} (hg : Integrable g (area 3)) :
    ∫ x, g x ∂(area 3) = ∫ t in Ioo (-1) 1, ∫ ω, g (latitude t ω) ∂(area 2) :=
  (hg.hasIntegral.comp measurePreserving_latitude).left.eq.symm

lemma measurePreserving_height₀ :
    MeasurePreserving (fun x => x 0) (area 3)
      (ENNReal.ofReal (2 * π) • volume.restrict (Ioo (-1) 1)) := by
  refine ⟨measurable_pi_apply _, ?_⟩
  rw [← measurePreserving_latitude.map_eq,
    Measure.map_map (measurable_pi_apply _) measurePreserving_latitude.measurable]
  simp only [Function.comp_def, latitude_head]
  rw [Measure.map_fst_prod, area_two_univ]

lemma measurePreserving_height {v : X 3} (hv : v ∈ shell 3) :
    MeasurePreserving (fun x => v ⬝ᵥ x) (area 3)
      (ENNReal.ofReal (2 * π) • volume.restrict (Ioo (-1) 1)) := by
  obtain ⟨U, hU, hUv⟩ := exists_map_of_len
    (show len v = len (axis (X 3) 0) by rw [len_of_mem_shell hv, len_axis])
  have e : (fun x => v ⬝ᵥ x) = (fun x : X 3 => x 0) ∘ U := by
    funext x
    rw [← dot_map_of_len U hU, hUv, axis_dot]
    rfl
  rw [e]
  exact measurePreserving_height₀.comp (area_preserving U hU)

lemma integral_height {v : X 3} (hv : v ∈ shell 3) {g : ℝ → E}
    (hg : IntegrableOn g (Ioo (-1) 1)) :
    ∫ x, g (v ⬝ᵥ x) ∂(area 3) = (2 * π) • ∫ t in Ioo (-1) 1, g t := by
  have h := hg.hasIntegral.smul_measure (c := ENNReal.ofReal (2 * π)) (by finiteness)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  exact (h.comp (measurePreserving_height hv)).eq

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
