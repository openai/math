module

public import OAI.NumberTheory.Langlands.AEB.Rapid.Weight.Weighted
import OAI.NumberTheory.Langlands.Continuity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted smoothing envelope

For a continuous function of controlled growth and a sufficiently large
weight. Tests in the weighted regular representation give actual smoothed
(averaged) functions of controlled growth, equivariantly. Smoothness in the
sense of differentiability is not asked for here; later we'll input smooth
vectors to the representation.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AEB.Rapid

open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

structure Envelope (μ : Measure G) (f : G → ℂ) (p : Weight G) where
  continuous : Continuous f
  C : ℝ
  pos : 0 < C
  bound (g) : ‖f g‖ ≤ C * p g
  w : Weight G
  budget : MemLp (fun x => p x / w x) 2 μ

namespace Envelope

variable {μ : Measure G} {f : G → ℂ} {p : Weight G}
variable (E : Envelope μ f p)

local notation "H" => Lp ℂ 2 μ

def kernel (v : H) (x : G) : ℂ := v x / E.w x

lemma integrable_fee (v : H) :
    Integrable (fun x => p x * ‖E.kernel v x‖) μ := by
  apply (E.budget.integrable_mul (Lp.memLp v).norm).congr
  refine .of_forall fun x => ?_
  dsimp only [kernel, Pi.mul_apply]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (E.w.pos _)]
  ring

variable [BorelSpace G]

lemma measurable_kernel (v : H) : Measurable (E.kernel v) :=
  (Lp.stronglyMeasurable v).measurable.div
    (Complex.continuous_ofReal.comp E.w.continuous).measurable

lemma integrable_kernel (v : H) : Integrable (E.kernel v) μ :=
  (E.integrable_fee v).mono' (E.measurable_kernel v).aestronglyMeasurable
    (.of_forall fun x => le_mul_of_one_le_left (norm_nonneg _) (p.one_le x))

def sampleFn (g x : G) : ℂ :=
  conj (f (g * x) / E.w x)

omit [BorelSpace G] in
lemma fee_bound (g x) : ‖E.sampleFn g x‖ ≤ E.C * p g * ‖p x / E.w x‖ := by
  rw [sampleFn, RCLike.norm_conj, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (E.w.pos _),
    Real.norm_eq_abs, abs_of_pos (div_pos (p.pos _) (E.w.pos _)), ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (E.w.pos _).le
  refine (E.bound _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (p.mul ..) E.pos.le

variable [IsTopologicalGroup G]

omit [BorelSpace G] in
lemma continuous_sample (g) : Continuous (E.sampleFn g) := by
  refine Complex.continuous_conj.comp
    ((E.continuous.comp (continuous_const.mul continuous_id)).div
      (Complex.continuous_ofReal.comp E.w.continuous) ?_)
  exact fun x => Complex.ofReal_ne_zero.mpr (E.w.pos x).ne'

lemma memLp (g) : MemLp (E.sampleFn g) 2 μ :=
  E.budget.of_le_mul (E.continuous_sample g).aestronglyMeasurable
    (.of_forall (E.fee_bound g))

def sample (g : G) : H := (E.memLp g).toLp _

lemma ae_sample (g) : E.sample g =ᵐ[μ] E.sampleFn g :=
  (E.memLp g).coeFn_toLp

/-- Evaluating the smoothed function at g. -/
def atPoint (g : G) : H →L[ℂ] ℂ := innerSL ℂ (E.sample g)

/-- Weighted smoothing. -/
def tune : H →ₗ[ℂ] (G → ℂ) :=
  LinearMap.pi fun g => (E.atPoint g).toLinearMap

lemma integrand (v : H) (g) :
    (fun x => ⟪E.sample g x, v x⟫_ℂ) =ᵐ[μ] fun x => f (g * x) * E.kernel v x := by
  filter_upwards [E.ae_sample g] with x h
  rw [h, RCLike.inner_apply, sampleFn, starRingEnd_self_apply, kernel]
  ring

lemma integrable (v : H) (g) :
    Integrable (fun x => f (g * x) * E.kernel v x) μ :=
  (L2.integrable_inner ..).congr (E.integrand v g)

lemma value (v : H) (g) :
    E.tune v g = ∫ x, f (g * x) * E.kernel v x ∂μ :=
  (L2.inner_def ..).trans (integral_congr_ae (E.integrand v g))

lemma growth : ∃ C, 0 < C ∧ ∀ v g, ‖E.tune v g‖ ≤ C * ‖v‖ * p g := by
  let B := E.budget.toLp _
  refine ⟨E.C * (‖B‖ + 1), mul_pos E.pos (by positivity), fun v g => ?_⟩
  calc
    _ ≤ ‖E.sample g‖ * ‖v‖ := norm_inner_le_norm ..
    _ ≤ E.C * p g * ‖B‖ * ‖v‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [E.ae_sample g, E.budget.coeFn_toLp] with x h h'
      change ‖_‖ ≤ _ * ‖E.budget.toLp _ x‖
      rw [h, h']
      exact E.fee_bound ..
    _ ≤ E.C * p g * (‖B‖ + 1) * ‖v‖ := by
      have := mul_pos E.pos (p.pos g)
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    _ = _ := by ring

lemma detect [μ.IsOpenPosMeasure] (hf : f ≠ 0) : ∃ v, E.tune v 1 ≠ 0 := by
  refine ⟨E.sample 1, fun h => hf ?_⟩
  change ⟪E.sample 1, E.sample 1⟫_ℂ = _ at h
  have he : E.sampleFn 1 = 0 := by
    apply Measure.eq_of_ae_eq (μ := μ) _ (E.continuous_sample 1) continuous_const
    refine (E.ae_sample 1).symm.trans ?_
    rw [inner_self_eq_zero.mp h]
    exact Lp.coeFn_zero ..
  funext x
  simpa [sampleFn, (E.w.pos x).ne'] using congrFun he x

section
variable [μ.IsMulLeftInvariant]

lemma equiv (v : H) (g h) : E.tune v (g*h) = E.tune (E.w.act h v) g := by
  rw [E.value, E.value]
  nth_rw 2 [← integral_mul_left_eq_self _ h]
  apply integral_congr_ae
  filter_upwards [(measurePreserving_mul_left μ h).quasiMeasurePreserving.ae
    (E.w.ae h v)] with x hx
  simp only [mul_assoc, kernel, hx, Weight.ratio, inv_mul_cancel_left, Complex.ofReal_div]
  have hw (y) : (E.w y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (E.w.pos _).ne'
  field_simp [hw]

variable [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]
  [WeaklyLocallyCompactSpace G]

lemma joint {X : Type*} [TopologicalSpace X] {g : X → G} {v : X → H}
    (hg : Continuous g) (hv : Continuous v) :
    Continuous (fun x => E.tune (v x) (g x)) := by
  have h : Continuous (fun x => E.tune (E.w.act (g x) (v x)) 1) :=
    (E.atPoint 1).continuous.comp ((E.w.regular μ).continuous_ρ_apply hg hv)
  simpa [← E.equiv] using h

end

/-- Passing a testing functional through the smoothing. -/
lemma swap [SFinite μ] [SecondCountableTopology G]
    {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {r : X → G} {a : X → ℂ} (hr : Measurable r) (ha : Measurable a)
    (bound : ∃ C, ∀ z x, ‖a z * f (r z * x)‖ ≤ C * p x)
    (v : H) :
    (∫ z, a z * E.tune v (r z) ∂ν) =
      ∫ x, (∫ z, a z * f (r z * x) ∂ν) * E.kernel v x ∂μ := by
  simp_rw [E.value, ← integral_const_mul, ← integral_mul_const, ← mul_assoc]
  apply integral_integral_swap
  obtain ⟨C, h⟩ := bound
  refine (((E.integrable_fee v).comp_snd ν).const_mul C).mono' ?_ (.of_forall fun y => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    exact ((ha.comp measurable_fst).mul (E.continuous.measurable.comp
      ((hr.comp measurable_fst).mul measurable_snd))).mul
        ((E.measurable_kernel v).comp measurable_snd)
  · rw [Function.uncurry_apply_pair, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h _ _) (norm_nonneg _)

end Envelope

end OAI.NumberTheory.Langlands.AEB.Rapid
