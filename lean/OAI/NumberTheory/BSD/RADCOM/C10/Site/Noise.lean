module

public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Geometry
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Smooth noise

Construct small noise with two scores: first score square-integrable.
One-variable score identities under test function translations.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Isle

open MeasureTheory Filter Topology

@[expose] public def Air.Shift (n : Air) (h k : n.Ω → ℝ) : Prop :=
  ∀ {g : ℝ → ℝ}, Continuous g →
    HasDerivAt (fun t => ∫ ω, g (t + n.θ ω) * h ω ∂n.Ω.μ)
      (∫ ω, g (n.θ ω) * k ω ∂n.Ω.μ) 0

public structure Noise extends Air where
  ξ : Ω → ℝ
  ξ₂ : Ω → ℝ
  measurable : Measurable ξ
  square : MemLp ξ 2 Ω.μ
  integrable : Integrable ξ₂ Ω.μ
  shift : toAir.Shift (fun _ => 1) ξ
  shift₂ : toAir.Shift ξ ξ₂

namespace Bell

variable (r : {r : ℝ // 0 < r})

def bell : ContDiffBump (-r.val / 2) where
  rIn := r.val / 4
  rOut := r.val / 2
  rIn_pos := by linarith [r.property]
  rIn_lt_rOut := by linarith [r.property]

def Z : ℝ := ∫ x, (bell r x)^2

def p (x : ℝ) : ℝ := (bell r x)^2 / Z r

lemma Z_pos : 0 < Z r := by
  have hc := (bell r).continuous.pow 2
  have hk := (bell r).hasCompactSupport.comp_left (g := (·^2)) (by simp)
  rw [Z, integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _)
    (hc.integrable_of_hasCompactSupport hk)]
  apply hc.isOpen_support.measure_pos volume
  refine ⟨-r.val / 2, ?_⟩
  rw [Function.mem_support, Pi.pow_apply, (bell r).one_of_mem_closedBall
    (Metric.mem_closedBall_self (bell r).rIn_pos.le)]
  norm_num

lemma bell_diff : ContDiff ℝ (1+1) (bell r) := (bell r).contDiff (n := 2)

lemma p_nonneg (x : ℝ) : 0 ≤ p r x :=
  div_nonneg (sq_nonneg _) (Z_pos r).le

lemma p_diff : ContDiff ℝ (1+1) (p r) :=
  ((bell_diff r).pow _).div_const _

lemma p_compact : HasCompactSupport (p r) :=
  (bell r).hasCompactSupport.comp_left (g := fun t => t^2 / Z r) (by simp)

lemma p_int : Integrable (p r) :=
  (p_diff r).continuous.integrable_of_hasCompactSupport (p_compact r)

lemma p_mass : ∫ x, p r x = 1 := by
  unfold p
  rw [integral_div, ← Z, div_self (Z_pos r).ne']

lemma p_deriv_diff : ContDiff ℝ 1 (deriv (p r)) :=
  (contDiff_succ_iff_deriv.mp (p_diff r)).2.2

lemma bell_deriv (x : ℝ) : HasDerivAt (bell r) (deriv (bell r) x) x :=
  ((bell_diff r).differentiable (by simp) x).hasDerivAt

lemma bell_flat {x} (h : p r x = 0) :
    bell r x = 0 ∧ deriv (bell r) x = 0 := by
  have h₁ : bell r x = 0 := by simpa [p, (Z_pos r).ne'] using h
  exact ⟨h₁, IsLocalMin.deriv_eq_zero
    (Eventually.of_forall fun _ => h₁.le.trans (bell r).nonneg)⟩

lemma p_deriv :
    deriv (p r) = fun x => 2 * bell r x * deriv (bell r) x / Z r := by
  funext x
  unfold p; simpa using (((bell_deriv r x).pow 2).div_const (Z r)).deriv

lemma p_zero₁ {x} (h : p r x = 0) : deriv (p r) x = 0 := by
  simp [p_deriv, (bell_flat r h).1]

lemma p_zero₂ {x} (h : p r x = 0) : deriv (deriv (p r)) x = 0 := by
  have h₂ := (((contDiff_succ_iff_deriv.mp (bell_diff r)).2.2).differentiable
    (by simp) x).hasDerivAt
  rw [p_deriv]
  have t := ((((bell_deriv r x).const_mul 2).mul h₂).div_const (Z r)).deriv
  simpa [(bell_flat r h).1, (bell_flat r h).2] using t

def q (x : ℝ) := deriv (p r) x / p r x
def v (x : ℝ) := deriv (deriv (p r)) x / p r x

lemma q_meas : Measurable (q r) :=
  (p_deriv_diff r).continuous.measurable.div (p_diff r).continuous.measurable

lemma v_meas : Measurable (v r) :=
  ((p_deriv_diff r).continuous_deriv le_rfl).measurable.div (p_diff r).continuous.measurable

lemma p_q (x) : p r x * q r x = deriv (p r) x := by
  by_cases h : p r x = 0
  · rw [p_zero₁ r h, h, zero_mul]
  · exact mul_div_cancel₀ _ h

lemma p_v (x) : p r x * v r x = deriv (deriv (p r)) x := by
  by_cases h : p r x = 0
  · rw [p_zero₂ r h, h, zero_mul]
  · exact mul_div_cancel₀ _ h

lemma q_sq : Integrable (fun x => p r x * (q r x)^2) := by
  have eq (x) : p r x * (q r x)^2 = 4 * (deriv (bell r) x)^2 / Z r := by
    by_cases h : p r x = 0
    · rw [(bell_flat r h).2, h]; simp
    have h' : bell r x ≠ 0 := by intro e; simp [p, e] at h
    have := Z_pos r
    simp only [q, p_deriv, p]
    field_simp
    ring
  simp only [eq]
  have hc : Continuous (fun x => 4 * (deriv (bell r) x)^2 / Z r) :=
    (continuous_const.mul (((bell_diff r).continuous_deriv (by simp)).pow 2)).div_const _
  apply hc.integrable_of_hasCompactSupport
  simpa only [Function.comp_def] using
    ((bell r).hasCompactSupport.deriv.comp_left (g := fun t => 4 * t^2 / Z r) (by simp))

abbrev Ω := Set.Icc (-r.val) 0

def clip : ℝ → Ω r :=
  Set.projIcc _ _ (neg_nonpos.mpr r.property.le)

lemma clip_meas : Measurable (clip r) := continuous_projIcc.measurable

lemma clip_eq {x} (h : p r x ≠ 0) : (clip r x).val = x := by
  have hx : x ∈ Function.support (bell r) := by
    exact fun e => h (by simp [p, e])
  rw [(bell r).support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hx
  have hx' : x ∈ Ω r := by
    change _ ∧ _
    change -(r.val / 2) < _ ∧ _ < r.val / 2 at hx
    constructor <;> linarith
  rw [clip, Set.projIcc_of_mem _ hx']

def density (x : ℝ) := ENNReal.ofReal (p r x)

lemma density_meas : Measurable (density r) :=
  (p_diff r).continuous.measurable.ennreal_ofReal

lemma density_fin : ∀ᵐ x ∂volume, density r x < ⊤ :=
  Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

def μ : Measure (Ω r) := (volume.withDensity (density r)).map (clip r)

instance : IsProbabilityMeasure (μ r) where
  measure_univ := by
    rw [μ, Measure.map_apply (clip_meas r) MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    unfold density
    rw [← ofReal_integral_eq_lintegral_ofReal (p_int r)
      (Eventually.of_forall (p_nonneg r)), p_mass]
    simp

lemma density_weight (f : ℝ → ℝ) :
    (fun x => (density r x).toReal • f (clip r x)) = (fun x => p r x * f x) := by
  funext x
  rw [density, ENNReal.toReal_ofReal (p_nonneg r _), smul_eq_mul]
  by_cases h : p r x = 0
  · simp [h]
  · rw [clip_eq r h]

lemma integrable {f : ℝ → ℝ} (hf : Measurable f)
    (h : Integrable (fun x => p r x * f x)) :
    Integrable (fun x : Ω r => f x) (μ r) := by
  have hf' : Measurable (fun x : Ω r => f x) := hf.comp measurable_subtype_coe
  rw [μ, integrable_map_measure
    hf'.aestronglyMeasurable (clip_meas r).aemeasurable,
    integrable_withDensity_iff_integrable_smul' (density_meas r) (density_fin r)]
  simp only [Function.comp_def, density_weight]
  exact h

lemma integral_eq {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x : Ω r, f x ∂μ r) = ∫ x, p r x * f x := by
  have hf' : Measurable (fun x : Ω r => f x) := hf.comp measurable_subtype_coe
  rw [μ, integral_map (clip_meas r).aemeasurable
    hf'.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (density_meas r) (density_fin r)]
  simp only [density_weight]

abbrev air : Air where
  Ω := {carrier := Ω r, μ := μ r}
  θ x := -(x : ℝ)
  cont := continuous_subtype_val.neg
  nonneg x := neg_nonneg.mpr x.property.2

lemma transform (t : ℝ) {g w d : ℝ → ℝ} (hg : Continuous g) (hw : Measurable w)
    (hd : ∀ x, p r x * w x = d x) :
    (∫ x : Ω r, g (t + -(x : ℝ)) * w x ∂μ r) =
      convolution d g (ContinuousLinearMap.mul ℝ ℝ) volume t := by
  have hf : Measurable (fun x => g (t + -x) * w x) :=
    (hg.measurable.comp (measurable_const.add measurable_id.neg)).mul hw
  refine (integral_eq r hf).trans ?_
  unfold convolution
  apply integral_congr_ae
  filter_upwards with x
  change p r x * (g (t + -x) * w x) = d x * g (t - x)
  rw [← hd, sub_eq_add_neg]; ring

lemma shift {w k d : ℝ → ℝ} (hw : Measurable w) (hk : Measurable k)
    (hd : ContDiff ℝ 1 d) (hc : HasCompactSupport d)
    (h : ∀ x, p r x * w x = d x)
    (h' : ∀ x, p r x * k x = deriv d x) :
    (air r).Shift (fun x => w x) (fun x => k x) := by
  intro g hg
  have t := hc.hasDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    hd (hg.locallyIntegrable (μ := volume)) 0
  have eq : _ = convolution d g (ContinuousLinearMap.mul ℝ ℝ) volume :=
    funext (fun t => transform r t hg hw h)
  rw [← eq,
    ← transform r 0 hg hk h'] at t
  simpa only [zero_add] using! t

def noise : Noise where
  toAir := air r
  ξ x := q r x
  ξ₂ x := v r x
  measurable := (q_meas r).comp measurable_subtype_coe
  square := by
    refine (memLp_two_iff_integrable_sq
      (((q_meas r).comp measurable_subtype_coe).aestronglyMeasurable)).mpr ?_
    exact integrable r ((q_meas r).pow_const _) (q_sq r)
  integrable := by
    apply integrable r (v_meas r)
    simp only [p_v]
    exact ((p_deriv_diff r).continuous_deriv le_rfl).integrable_of_hasCompactSupport
      (p_compact r).deriv.deriv
  shift := shift r (w := fun _ => 1) measurable_const (q_meas r)
    ((p_diff r).of_le (by simp)) (p_compact r) (fun _ => mul_one _) (p_q r)
  shift₂ := shift r (q_meas r) (v_meas r) (p_deriv_diff r) (p_compact r).deriv
    (p_q r) (p_v r)

end Bell

public theorem Noise.exists_small {r : ℝ} (hr : 0 < r) :
    ∃ n : Noise, ∀ ω, n.θ ω ≤ r := by
  refine ⟨Bell.noise ⟨r,hr⟩, fun x => ?_⟩
  exact neg_le.mp x.property.1

end OAI.NumberTheory.BSD.RADCOM.C10.Isle
