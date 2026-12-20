module
public import Mathlib.Topology.Algebra.Star.Unitary
public import OAI.NumberTheory.Transcendence.TensorRate.MeanWidth
public import OAI.NumberTheory.HeckeWeil.Prism.Pupil.Hinge

/-!
# Radial averaging of homogeneous profiles over the orthogonal group
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Classical
namespace OAI.NumberTheory.HeckeWeil.Prism

namespace Pupil

open MeasureTheory Real T OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace ENNReal

/-- Full orthogonal group. -/
abbrev Sweep := unitary (Site →L[ℝ] Site)

local instance : ContinuousStar (Site →L[ℝ] Site) :=
  ⟨ContinuousLinearMap.adjoint.continuous⟩

local instance : CompactSpace Sweep := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_sphere 0 1).of_isClosed_subset isClosed_unitary ?_
  intro u hu
  rw [Metric.mem_sphere, dist_zero_right]
  exact CStarRing.norm_of_mem_unitary hu

/-- Haar probability. -/
abbrev haar : Measure Sweep := Measure.haarMeasure ⊤

local instance : IsProbabilityMeasure haar :=
  ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩

/-- Orthogonals act by linear isometries. -/
abbrev orthogonal := (Unitary.linearIsometryEquiv : Sweep ≃* (Site ≃ₗᵢ[ℝ] Site))

/-- Spherical average. -/
def orbit (f : Site → ℝ) (x : Site) :=
  ∫ g, f (orthogonal g⁻¹ x) ∂haar

theorem orbit_eq {x y : Site} (h : ‖x‖ = ‖y‖) (f : Site → ℝ) :
    orbit f x = orbit f y := by
  obtain ⟨u, hu⟩ := orthogonal.surjective (ℝ ∙ (x - y))ᗮ.reflection
  have yu : orthogonal u x = y := by rw [hu]; exact Submodule.reflection_sub h
  unfold orbit
  rw [← integral_mul_left_eq_self _ u⁻¹]
  simp_rw [mul_inv_rev, inv_inv, map_mul, ← yu]
  rfl

/-- Positive homogeneity (degree one). -/
def Hom (f : Site → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ x, f (c • x) = c * f x

theorem orbit_radius {f} (hf : Hom f) (x : Site) :
    orbit f x = ‖x‖ * orbit f pole := by
  rcases eq_or_ne x 0 with rfl | h
  · have : f 0 = 0 := by
      have := hf 2 (by norm_num) 0
      rw [smul_zero] at this
      linarith
    simp [orbit, this]
  rw [orbit_eq (y := ‖x‖ • pole) (by simp [norm_smul, norm_pole])]
  unfold orbit
  simp_rw [map_smul, hf _ (norm_pos_iff.mpr h), integral_const_mul]

/-- Integrate a homogeneous function against any radial measure by averaging. -/
theorem radial_average {μ : Measure Site} [SFinite μ]
    (inv : ∀ e : Site ≃ₗᵢ[ℝ] Site, Measure.map e μ = μ)
    {f} (hf : Hom f) (mf : Measurable f) (i : Integrable f μ) :
    (∫ x, f x ∂μ) = (∫ x, ‖x‖ ∂μ) * orbit f pole := by
  let F (x : Site) (g : Sweep) := f (orthogonal g⁻¹ x)
  have m : Measurable (Function.uncurry F) :=
    mf.comp (show Continuous (fun p : Site × Sweep =>
      (p.2⁻¹.val : Site →L[ℝ] Site) p.1) from
        (continuous_subtype_val.comp continuous_snd.inv).clm_apply continuous_fst).measurable
  have ig (g : Sweep) : Integrable (fun x => F x g) μ := by
    have t : Integrable f (Measure.map (orthogonal g⁻¹) μ) := by rw [inv]; exact i
    exact t.comp_measurable (orthogonal g⁻¹).continuous.measurable
  have norm (g : Sweep) : (∫ x, ‖F x g‖ ∂μ) = ∫ x, ‖f x‖ ∂μ := by
    unfold F
    rw [← integral_map (orthogonal g⁻¹).continuous.aemeasurable mf.norm.aestronglyMeasurable, inv]
  have ip : Integrable (Function.uncurry F) (μ.prod haar) := by
    refine (integrable_prod_iff' m.aestronglyMeasurable).mpr ⟨.of_forall ig, ?_⟩
    exact (integrable_const _).congr (.of_forall fun g => (norm g).symm)
  rw [← integral_mul_const]
  simp_rw [← orbit_radius hf, orbit]
  rw [integral_integral_swap ip]
  have v (g : Sweep) : (∫ x, F x g ∂μ) = ∫ x, f x ∂μ := by
    unfold F
    rw [← integral_map (orthogonal g⁻¹).continuous.aemeasurable mf.aestronglyMeasurable, inv]
  simp_rw [v]
  simp

open ProbabilityTheory

theorem gauss_integrable (f : PL Site) : Integrable f (stdGaussian Site) := by
  obtain ⟨K, _, g⟩ := growth f
  exact (((integrable_const 1).add IsGaussian.integrable_fun_id.norm).const_mul K).mono'
    (by fun_prop) (.of_forall fun x => g x)

/-- Positive-part calibration. -/
def plus : PL Site := (Pair.mk pole 0).pl⁺

theorem plus_apply (x : Site) : plus x = ⟪pole, x⟫⁺ := by
  change (⟪pole, x⟫ + 0)⁺ = _
  rw [add_zero]

theorem plus_hom : Hom plus := by
  intro c hc x
  rw [plus_apply, plus_apply, real_inner_smul_right]
  simp [posPart_def, mul_max_of_nonneg _ _ hc.le]

theorem plus_bose {q} (hq : 0 < q) :
    (∫ x, plus x ∂bose q) = log q := by
  simpa only [sub_zero, ← plus_apply, norm_pole, div_one, partition_zero hq, one_mul]
    using bose_hinge pole (.inr ⟨hq, le_rfl⟩)

theorem plus_gauss :
    √(2 * π) * (∫ x, plus x ∂stdGaussian Site) = 1 := by
  let φ := innerSL ℝ pole
  have i : Integrable (fun x => φ x) (stdGaussian Site) :=
    IsGaussian.integrable_fun_id.const_inner pole
  have t : √(2 * π) * (∫ x, |φ x| ∂stdGaussian Site) = 2 := by
    simpa only [φ, innerSL_apply_apply, real_inner_comm pole, norm_pole, mul_one] using
      OAI.NumberTheory.Transcendence.TensorRate.DiagonalPrice.normalized_integral_abs_inner pole
  rw [integral_abs_eq_two_mul_integral_posPart_sub_integral i,
    integral_strongDual_stdGaussian, sub_zero] at t
  simp_rw [plus_apply]
  change _ * (∫ x, (φ x)⁺ ∂stdGaussian Site) = _
  linarith only [t]

private theorem cross_aux {A B C D a b f g : ℝ}
    (hA : A = a * f) (hB : B = b * g) (hC : C = b * f) (hD : D = a * g) :
    A * B = C * D := by rw [hA, hB, hC, hD]; ring

-- Specialized separately for elaboration performance
theorem gauss_map (e : Site ≃ₗᵢ[ℝ] Site) :
    Measure.map e (stdGaussian Site) = stdGaussian Site :=
  stdGaussian_map e

theorem bose_sfinite (q) : SFinite (bose q) := by unfold bose; infer_instance

theorem bose_map (q) (e : Site ≃ₗᵢ[ℝ] Site) :
    Measure.map e (bose q) = bose q :=
  (bose_radial q e.measurePreserving e.norm_map).map_eq

theorem bose_cross {q} (hq : 0 < q) (f g : PL Site) (hf : Hom f) (hg : Hom g) :
    (∫ x, f x ∂bose q) * (∫ x, g x ∂stdGaussian Site) =
      (∫ x, f x ∂stdGaussian Site) * (∫ x, g x ∂bose q) := by
  have := bose_sfinite q
  have B (f : PL Site) (hf : Hom f) := radial_average (bose_map q) hf
    f.continuous.measurable (bose_PL hq f)
  have G (f : PL Site) (hf : Hom f) :=
    radial_average gauss_map hf f.continuous.measurable (gauss_integrable f)
  exact cross_aux (B f hf) (G g hg) (G f hf) (B g hg)

/-- Homogeneous Bose and Gaussian integrals are proportional. -/
theorem bose_hom {q} (hq : 0 < q) (f : PL Site) (hf : Hom f) :
    (∫ x, f x ∂bose q) = sqrt (2 * π) * (∫ x, f x ∂stdGaussian Site) * log q := by
  calc
    _ = (∫ x, f x ∂bose q) * (√(2 * π) * (∫ x, plus x ∂stdGaussian Site)) := by
      rw [plus_gauss, mul_one]
    _ = _ := by rw [mul_left_comm, bose_cross hq f plus hf plus_hom, plus_bose hq, mul_assoc]

end Pupil
end OAI.NumberTheory.HeckeWeil.Prism
