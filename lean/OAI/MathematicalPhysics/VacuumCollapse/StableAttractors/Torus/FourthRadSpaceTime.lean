module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadTorus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Space-time integrals and norms on a cylinder

Fubini, energy identity on slices, trace inequality.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open Extensions

open MeasureTheory _root_.Filter Set
open scoped Real ComplexConjugate

variable {d : ℕ}

/-- Normalized measure on an interval, agreeing on a period with
the temporal part of the torus measure. -/
def sliceMeasure (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (2 * π)⁻¹ • volume.restrict (Ioc a b)

/-- Restrict to an interval in time. -/
def slabMeasure (d : ℕ) (a b : ℝ) : Measure (X (d+1)) :=
  (μ (d+1)).restrict {x | x 0 ∈ Ioc a b}

variable {a b : ℝ}

lemma sliceMeasure_univ : sliceMeasure a b univ = ENNReal.ofReal ((2 * π)⁻¹ * (b - a)) := by
  rw [sliceMeasure, Measure.smul_apply, Measure.restrict_apply_univ,
      Real.volume_Ioc, smul_eq_mul, ENNReal.ofReal_mul (by positivity)]

instance : IsFiniteMeasure (sliceMeasure a b) where
  measure_univ_lt_top := by rw [sliceMeasure_univ]; exact ENNReal.ofReal_lt_top

instance : IsProbabilityMeasure (sliceMeasure (-π) π) := by
  constructor
  rw [sliceMeasure_univ]
  rw [sub_neg_eq_add, ← two_mul, inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

lemma cons_cube_iff (u : ℝ) (x : X d) :
    X.cons u x ∈ cube (d+1) ↔ u ∈ Ioc (-π) π ∧ x ∈ cube d := by
  simp [cube, Fin.forall_fin_succ]

lemma μ_cons (d : ℕ) : MeasurePreserving (fun p : ℝ × X d => X.cons p.1 p.2)
    ((sliceMeasure (-π) π).prod (μ d)) (μ (d+1)) := by
  have hc : ENNReal.ofReal (cvol (d+1)) = ENNReal.ofReal (2 * π)⁻¹ * ENNReal.ofReal (cvol d) := by
    rw [cvol, cvol, pow_succ, mul_inv_rev, ENNReal.ofReal_mul (by positivity)]
  have h := (volume_cons d).restrict_preimage (measurableSet_cube (d+1))
  rw [show _ ⁻¹' cube (d+1) = Ioc (-π) π ×ˢ cube d from Set.ext fun _ => cons_cube_iff ..] at h
  rw [μ, μ, sliceMeasure, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, Measure.prod_restrict, hc]
  exact h.smul_measure _

lemma sliceMeasure_restrict (ha : -π ≤ a) (hb : b ≤ π) :
    (sliceMeasure (-π) π).restrict (Ioc a b) = sliceMeasure a b := by
  rw [sliceMeasure, Measure.restrict_smul, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc ha hb)]
  rfl

lemma slab_cons (d : ℕ) (ha : -π ≤ a) (hb : b ≤ π) :
    MeasurePreserving (fun p : ℝ × X d => X.cons p.1 p.2)
      ((sliceMeasure a b).prod (μ d)) (slabMeasure d a b) := by
  have hs : MeasurableSet {x : X (d+1) | x 0 ∈ Ioc a b} :=
    measurableSet_Ioc.preimage (measurable_pi_apply _)
  have h := (μ_cons d).restrict_preimage hs
  rw [show (fun p : ℝ × X d => X.cons p.1 p.2) ⁻¹' _ = Ioc a b ×ˢ univ by ext; simp,
      ← Measure.prod_restrict, Measure.restrict_univ, sliceMeasure_restrict ha hb] at h
  exact h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : X (d+1) → E}

lemma integral_slice (hf : Continuous f) :
    ∫ x, f x ∂μ (d+1) =
      ∫ u, (∫ y, f (X.cons u y) ∂μ d) ∂sliceMeasure (-π) π := by
  rw [← (μ_cons d).integral_comp (measurableEmbedding_cons d)]
  exact integral_prod _ ((μ_cons d).integrable_comp_of_integrable (integrable_μ hf))

lemma integral_slab (hf : Continuous f) (ha : -π ≤ a) (hb : b ≤ π) :
    ∫ x, f x ∂slabMeasure d a b =
      ∫ u, (∫ y, f (X.cons u y) ∂μ d) ∂sliceMeasure a b := by
  rw [← (slab_cons d ha hb).integral_comp (measurableEmbedding_cons d)]
  exact integral_prod _ ((slab_cons d ha hb).integrable_comp_of_integrable
    (integrable_μ hf).restrict)

omit [NormedSpace ℝ E] in
lemma continuous_atU (hf : Continuous f) (u : ℝ) : Continuous (atU u f) :=
  hf.comp (continuous_const.xcons continuous_id)

lemma slab_ftc [CompleteSpace E] {g : X (d+1) → E} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ u y, HasDerivAt (fun t => f (X.cons t y)) (g (X.cons u y)) u)
    (ha : -π ≤ a) (hab : a ≤ b) (hb : b ≤ π) :
    ∫ x, g x ∂slabMeasure d a b = (2 * π)⁻¹ •
      ((∫ y, f (X.cons b y) ∂μ d) - ∫ y, f (X.cons a y) ∂μ d) := by
  have hh (y : X d) :
      ∫ u, g (X.cons u y) ∂sliceMeasure a b =
      (2 * π)⁻¹ • (f (X.cons b y) - f (X.cons a y)) := by
    rw [sliceMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
        ← intervalIntegral.integral_of_le hab]
    have hc : Continuous (fun u => g (X.cons u y)) :=
      hg.comp (continuous_id.xcons continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h u y)
      (hc.intervalIntegrable _ _)]
  rw [← (slab_cons d ha hb).integral_comp (measurableEmbedding_cons d),
      integral_prod_symm (fun p => g (X.cons p.1 p.2))
        ((slab_cons d ha hb).integrable_comp_of_integrable (integrable_μ hg).restrict)]
  simp only [hh, integral_smul]
  exact congrArg _ (integral_sub (integrable_μ (continuous_atU hf b))
    (integrable_μ (continuous_atU hf a)))

variable {u : X (d+1) → ℂ}

lemma n2t_nonneg (v : X d → ℂ) : 0 ≤ n2t v := norm2_nonneg _ _

lemma n2t_sq (v : X d → ℂ) : n2t v ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ d := norm2_sq _ _

lemma n2t_slice_sq (hu : Continuous u) :
    n2t u ^ 2 = ∫ t, n2t (atU t u) ^ 2 ∂sliceMeasure (-π) π := by
  simp only [n2t_sq]
  exact integral_slice (hu.norm.pow 2)

lemma integrable_slice_sq (hu : Continuous u) :
    Integrable (fun t => n2t (atU t u)^2) (sliceMeasure (-π) π) := by
  simp only [n2t_sq]
  exact ((μ_cons d).integrable_comp_of_integrable
    (integrable_μ (hu.norm.pow 2))).integral_prod_left

private lemma cont_pd (hu : ContDiff ℝ 1 u) : Continuous (pd 0 u) :=
  (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma energy_identity (hu : ContDiff ℝ 1 u)
    (ha : -π ≤ a) (hab : a ≤ b) (hb : b ≤ π) :
    n2t (atU b u) ^ 2 - n2t (atU a u) ^ 2 =
    (4 * π) * (∫ x, pd 0 u x * conj (u x) ∂slabMeasure d a b).re := by
  have hc : Continuous (fun x => pd 0 u x * conj (u x)) := (cont_pd hu).mul hu.continuous.star
  have hg : Continuous (fun x => 2 * (pd 0 u x * conj (u x)).re) :=
    continuous_const.mul (Complex.continuous_re.comp hc)
  have h := slab_ftc (hu.continuous.norm.pow 2) hg (by
      intro t y
      rw [← Complex.inner]
      exact (hu.differentiable one_ne_zero _).along_time.norm_sq) ha hab hb
  have hre : ∫ x, (pd 0 u x * conj (u x)).re ∂slabMeasure d a b =
      (∫ x, pd 0 u x * conj (u x) ∂slabMeasure d a b).re :=
    integral_re (integrable_μ hc).restrict
  rw [integral_const_mul, hre, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (by positivity)] at h
  rw [n2t_sq, n2t_sq, show 4 * π = 2 * π * 2 by ring, mul_assoc, h]
  rfl

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
lemma Per.restrict_time (hf : Per f) (t : ℝ) :
    ∃ t' ∈ Ioc (-π) π, atU t' f = atU t f := by
  obtain ⟨k, hk⟩ := (existsUnique_cube (fun _ : Fin 1 => t)).exists
  refine ⟨t + step k 0, hk 0, ?_⟩
  funext y
  have he : X.cons (t + step k 0) y =
      X.cons t y + step (Pi.single 0 (k 0)) := by
    funext i
    cases i using Fin.cases <;> simp [step, lat]
  unfold atU
  rw [he, hf]

lemma integral_cs {v w : X (d+1) → ℂ} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ x, ‖w x‖ ≤ ‖u x‖ * ‖v x‖) :
    ‖∫ x, w x ∂slabMeasure d a b‖ ≤ n2t u * n2t v := by
  have u' := memLp_μ hu 2
  have v' := memLp_μ hv 2
  exact (norm_integral_le_norm2_mul (u'.restrict _) (v'.restrict _)
    (Eventually.of_forall h)).trans
    (mul_le_mul (norm2_restrict_le u' _) (norm2_restrict_le v' _)
      (norm2_nonneg _ _) (n2t_nonneg _))

lemma slice_difference (hu : ContDiff ℝ 1 u) (hp : Per u) (a b : ℝ) :
    |n2t (atU b u) ^ 2 - n2t (atU a u) ^ 2| ≤
      (4 * π) * (n2t (pd 0 u) * n2t u) := by
  have bound (a b : ℝ) (ha : a ∈ Ioc (-π) π) (hb : b ∈ Ioc (-π) π) (hab : a ≤ b) :
      |n2t (atU b u) ^ 2 - n2t (atU a u) ^ 2| ≤
      (4 * π) * (n2t (pd 0 u) * n2t u) := by
    rw [energy_identity hu ha.1.le hab hb.2, abs_mul, abs_of_pos (by positivity : 0 < 4 * π)]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (by positivity)
    exact integral_cs (cont_pd hu) hu.continuous (fun x => by simp)
  obtain ⟨s, hs, es⟩ := hp.restrict_time a
  obtain ⟨t, ht, et⟩ := hp.restrict_time b
  rw [← et, ← es]
  rcases le_total s t with h | h
  · exact bound s t hs ht h
  · rw [abs_sub_comm]; exact bound t s ht hs h

lemma slice_bound (hu : ContDiff ℝ 1 u) (hp : Per u) (t : ℝ) :
    n2t (atU t u) ^ 2 ≤ n2t u ^ 2 + (4 * π) * (n2t (pd 0 u) * n2t u) := by
  rw [← sub_le_iff_le_add, n2t_slice_sq hu.continuous]
  exact (ge_of_eq (by simp : ∫ _ : ℝ, _ ∂sliceMeasure (-π) π = _)).trans
    (integral_mono (integrable_const _) (integrable_slice_sq hu.continuous) (fun s =>
      sub_le_comm.mp ((le_abs_self _).trans (slice_difference hu hp s t))))

lemma slice_ae : ∀ᵐ t ∂sliceMeasure a b, t ∈ Ioc a b := by
  rw [sliceMeasure]
  rw [← Measure.restrict_smul]
  exact ae_restrict_mem measurableSet_Ioc

lemma slice_measure_bound {R : ℝ} (hR : 0 ≤ R) :
    (sliceMeasure (-π) π).real (Icc (-R) R) ≤ R := by
  unfold sliceMeasure
  have hm := Measure.restrict_le_self (μ := volume) (s := Ioc (-π) π) (Icc (-R) R)
  rw [Real.volume_Icc] at hm
  rw [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), inv_mul_le_iff₀ (by positivity)]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans ?_
  rw [sub_neg_eq_add, ENNReal.toReal_ofReal (by positivity), ← two_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.two_le_pi]) hR

lemma n2t_slice (hu : Continuous u) :
    n2t u = norm2 (sliceMeasure (-π) π) (fun t => n2t (atU t u)) := by
  rw [← sq_eq_sq₀ (n2t_nonneg _) (norm2_nonneg ..), norm2_sq, n2t_slice_sq hu]
  simp only [Real.norm_eq_abs, sq_abs]

lemma n2t_overU {v : X d → ℂ} (hv : Continuous v) : n2t (overU v) = n2t v := by
  have hc : Continuous (overU v) := hv.comp (X.tailL d).continuous
  have he (t : ℝ) : atU t (overU v) = v := by funext y; simp [atU, overU]
  rw [← sq_eq_sq₀ (n2t_nonneg _) (n2t_nonneg _), n2t_slice_sq hc]
  simp [he]

lemma n2t_zero_dim (v : X 0 → ℂ) (x : X 0) : n2t v = ‖v x‖ := by
  unfold n2t
  rw [show v = fun _ => v x from funext fun y => congrArg v (Subsingleton.elim y x)]
  simp [norm2_const]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
