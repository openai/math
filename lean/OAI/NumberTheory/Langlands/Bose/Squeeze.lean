module

public import OAI.NumberTheory.Langlands.Bose.Measure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Connector squeezing

Let `T` grow in the axial coordinate. The three-dimensional liquid on momentum
space, squeezed to a neighbourhood of the temperature plane and renormalized by
`|T|`, converges to the product of line volume with the liquid slice. We get convergence
against any L¹ test for the limiting measure, because each squeezed measure is bounded by
the limit and the densities converge pointwise a.e.

Also for more general densities (e.g. Gaussian), see `AxialDensity`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.Bose

/-- Squeeze in connector coordinate, keeping transverse plane coordinate. -/
def squeeze (t : ℝ) (x : Space) : ℝ × ℂ := (t * x.fst, x.snd)

@[fun_prop]
lemma continuous_squeeze (t : ℝ) : Continuous (squeeze t) := by
  unfold squeeze
  fun_prop

lemma squeeze_volume {t : ℝ} (ht : t ≠ 0) :
    ENNReal.ofReal |t| • volume.map (squeeze t) = volume.prod volume := by
  change ENNReal.ofReal |t| • volume.map
    (Prod.map (t * ·) id ∘ WithLp.ofLp) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), (WithLp.volume_preserving_ofLp ℝ ℂ).map_eq,
    Measure.volume_eq_prod, ← Measure.map_prod_map _ _ (by fun_prop) measurable_id,
    Measure.map_id, ← Measure.prod_smul_left, Real.smul_map_volume_mul_left ht]

/-- Nonnegative density continuous along the connector lines and dominated by its value
on the slicing plane (outside the line through zero can suffice). -/
structure AxialDensity where
  val : Space → ℝ
  nonneg : ∀ x, 0 ≤ val x
  measurable : Measurable val
  cont : ∀ z : ℂ, z ≠ 0 → ContinuousAt (fun x => val (pt x z)) 0
  le_slice : ∀ (x : ℝ) (z : ℂ), z ≠ 0 → val (pt x z) ≤ val (pt 0 z)

namespace AxialDensity

attribute [fun_prop] measurable

variable (d : AxialDensity)

def bulk : Measure Space :=
  volume.withDensity fun x => ENNReal.ofReal (d.val x)

def slice : Measure ℂ :=
  volume.withDensity fun z => ENNReal.ofReal (d.val (pt 0 z))

/-- Density after squeeze by nonzero `t`. For `t = 0`, the slice density. -/
def dval (t : ℝ) (x : ℝ × ℂ) : ℝ := d.val (pt (t⁻¹ * x.1) x.2)

def scaled (t : ℝ) : Measure (ℝ × ℂ) :=
  (volume.prod volume).withDensity fun x => ENNReal.ofReal (d.dval t x)

@[fun_prop]
lemma measurable_dval (t : ℝ) : Measurable (d.dval t) := by
  unfold dval pt
  fun_prop

lemma scaled_zero : d.scaled 0 = volume.prod d.slice := by
  rw [slice, prod_withDensity_right (by unfold pt; fun_prop)]
  simp [scaled, dval]

lemma squeeze_eq {t : ℝ} (ht : t ≠ 0) :
    ENNReal.ofReal |t| • d.bulk.map (squeeze t) = d.scaled t := by
  rw [bulk, scaled, ← squeeze_volume ht, withDensity_smul_measure]
  congr 1
  ext s hs
  have hm := (continuous_squeeze t).measurable
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs,
    setLIntegral_map hs (by fun_prop) hm]
  simp [dval, squeeze, ht]

private lemma ae_ne : ∀ᵐ x : ℝ × ℂ ∂(volume.prod volume), x.2 ≠ 0 :=
  Measure.quasiMeasurePreserving_snd.ae (show ∀ᵐ z : ℂ ∂volume, z ≠ 0 by simp [ae_iff])

lemma dval_le (t : ℝ) {x : ℝ × ℂ} (hx : x.2 ≠ 0) :
    d.dval t x ≤ d.dval 0 x := by
  simpa [dval] using d.le_slice (t⁻¹ * x.1) _ hx

lemma scaled_le (t : ℝ) : d.scaled t ≤ d.scaled 0 := by
  apply withDensity_mono
  filter_upwards [ae_ne] with x hx
  exact ENNReal.ofReal_le_ofReal (d.dval_le t hx)

lemma squeeze_le (t : ℝ) :
    ENNReal.ofReal |t| • d.bulk.map (squeeze t) ≤ volume.prod d.slice := by
  obtain rfl | ht := eq_or_ne t 0
  · simp
    exact bot_le
  rw [d.squeeze_eq ht, ← d.scaled_zero]
  exact d.scaled_le t

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℂ → E}

lemma integrable_map_squeeze {t : ℝ} (ht : t ≠ 0) (hf : Integrable f (volume.prod d.slice)) :
    Integrable f (d.bulk.map (squeeze t)) :=
  (integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top).mp
    (hf.mono_measure (d.squeeze_le t))

lemma integrable_squeeze {t : ℝ} (ht : t ≠ 0) (hf : Integrable f (volume.prod d.slice)) :
    Integrable (f ∘ squeeze t) d.bulk :=
  (d.integrable_map_squeeze ht hf).comp_measurable (continuous_squeeze t).measurable

variable [NormedSpace ℝ E]

lemma integral_squeeze {t : ℝ} (ht : t ≠ 0) (hf : Integrable f (volume.prod d.slice)) :
    |t| • (∫ x, f (squeeze t x) ∂d.bulk) = ∫ x, f x ∂(d.scaled t) := by
  rw [← d.squeeze_eq ht, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    integral_map (by fun_prop) (d.integrable_map_squeeze ht hf).1]

lemma tendsto_scaled (hf : Integrable f (d.scaled 0)) :
    Tendsto (fun t => ∫ x, f x ∂(d.scaled t)) (Bornology.cobounded ℝ)
      (𝓝 (∫ x, f x ∂(d.scaled 0))) := by
  have h (t : ℝ) : Measurable (fun x => (d.dval t x).toNNReal) :=
    (d.measurable_dval t).real_toNNReal
  have D (t : ℝ) (x : ℝ × ℂ) : 0 ≤ d.dval t x := d.nonneg _
  have I (t : ℝ) : Integrable (fun x => d.dval t x • f x) (volume.prod volume) := by
    simpa only [NNReal.smul_def, Real.coe_toNNReal _ (D _ _)] using
      (integrable_withDensity_iff_integrable_smul (h t)).mp (hf.mono_measure (d.scaled_le t))
  simp_rw [scaled, ENNReal.ofReal, integral_withDensity_eq_integral_smul (h _),
    NNReal.smul_def, Real.coe_toNNReal _ (D _ _)]
  have : (Bornology.cobounded ℝ).IsCountablyGenerated := by
    rw [← comap_norm_atTop]
    infer_instance
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun t => (I t).1)
    (.of_forall fun t => ?_) (I 0).norm ?_
  · filter_upwards [ae_ne] with x hx
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (D _ _), Real.norm_of_nonneg (D _ _)]
    exact mul_le_mul_of_nonneg_right (d.dval_le t hx) (norm_nonneg _)
  · filter_upwards [ae_ne] with x hx
    apply Tendsto.smul _ tendsto_const_nhds
    simp only [dval, inv_zero, zero_mul]
    exact (d.cont _ hx).tendsto.comp
      (by simpa using (tendsto_inv₀_cobounded (α := ℝ)).mul_const x.1)

lemma tendsto_squeeze (hf : Integrable f (volume.prod d.slice))
    {ι : Type*} {l : Filter ι} {t : ι → ℝ} (ht : Tendsto (fun i => |t i|) l atTop) :
    Tendsto (fun i => |t i| • ∫ x, f (squeeze (t i) x) ∂d.bulk) l
      (𝓝 (∫ x, f x ∂(volume.prod d.slice))) := by
  rw [← d.scaled_zero]
  refine ((d.tendsto_scaled (d.scaled_zero.symm ▸ hf)).comp
    (tendsto_norm_atTop_iff_cobounded.mp ht)).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  exact (d.integral_squeeze (abs_pos.mp hi) hf).symm

end AxialDensity

private lemma norm0 (z : ℂ) : ‖pt 0 z‖ = ‖z‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp

def liquidDensity : AxialDensity where
  val x := kernel3 ‖x‖
  nonneg x := by unfold kernel3; positivity
  measurable := by unfold kernel3; fun_prop
  cont z hz := by
    unfold kernel3
    refine ContinuousAt.div continuousAt_const (by unfold pt; fun_prop) ?_
    rw [norm0]
    positivity
  le_slice x z hz := by
    unfold kernel3
    rw [norm0]
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
    exact WithLp.norm_snd_le ℝ (pt x z)

@[simp] lemma bulk_liquidDensity : liquidDensity.bulk = liquid3 := rfl

@[simp] lemma slice_liquidDensity : liquidDensity.slice = slice := by
  simp [AxialDensity.slice, slice, liquidDensity, norm0]

lemma squeeze_liquid3_le (t : ℝ) :
    ENNReal.ofReal |t| • liquid3.map (squeeze t) ≤ volume.prod slice := by
  simpa using liquidDensity.squeeze_le t

lemma integrable_squeeze {f : ℝ × ℂ → ℝ} {t : ℝ} (ht : t ≠ 0)
    (hf : Integrable f (volume.prod slice)) :
    Integrable (f ∘ squeeze t) liquid3 :=
  liquidDensity.integrable_squeeze ht (by simpa)

lemma tendsto_squeeze {f : ℝ × ℂ → ℝ} (hf : Integrable f (volume.prod slice))
    {ι : Type*} {l : Filter ι} {t : ι → ℝ} (ht : Tendsto (fun i => |t i|) l atTop) :
    Tendsto (fun i => |t i| * ∫ x, f (squeeze (t i) x) ∂liquid3) l
      (𝓝 (∫ x, f x ∂(volume.prod slice))) := by
  rw [← slice_liquidDensity] at *
  exact liquidDensity.tendsto_squeeze hf ht

end OAI.NumberTheory.Langlands.Bose
