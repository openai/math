module

public import OAI.NumberTheory.Langlands.Bose.NuAPI
import OAI.NumberTheory.Langlands.Bose.SlabCall
import OAI.NumberTheory.Langlands.Tensor.Support
import OAI.NumberTheory.Langlands.Tensor.Gaussian
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LambdaProjection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Slabs and width -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Probability.Langlands

open _root_.MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace
open ProbabilityTheory ArithmeticIntersections.Measurements Tensor Real

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

public theorem ae_abs_inner_ne {u : E} (hu : u ≠ 0) (a : ℝ) :
    ∀ᵐ z ∂Λ E, |⟪u, z⟫| ≠ a := by
  have h (c : ℝ) : ∀ᵐ z ∂Λ E, ⟪u, z⟫ ≠ c := by
    refine ae_of_ae_map (p := fun x => x ≠ c) (f := fun z => ⟪u, z⟫) (by fun_prop) ?_
    rw [map_Λ_inner hu, ae_iff]
    simp only [not_not, ne_eq, ofPred_eq_eq_singleton, Measure.smul_apply]
    rw [Λ_ac (measure_singleton c), smul_zero]
  filter_upwards [h a, h (-a)] with z h₁ h₂
  rcases abs_choice ⟪u, z⟫ with h|h
  · rwa [h]
  · rw [h, ne_eq, neg_eq_iff_eq_neg]
    exact h₂

private theorem ae_gauss_pos {u : E} (hu : u ≠ 0) :
    ∀ᵐ z ∂stdGaussian E, 0 < |⟪u, z⟫| := by
  have : Nontrivial E := ⟨u, 0, hu⟩
  have hac : stdGaussian E ≪ Λ E := by
    rw [stdGaussian_density]
    exact (withDensity_absolutelyContinuous ..).trans ac_Λ
  exact hac.ae_le ((ae_abs_inner_ne hu 0).mono fun _ h => (abs_nonneg _).lt_of_ne' h)

variable {u : E} {a b : ℝ}

private theorem linear (hu : u ≠ 0) (a : ℝ) {s : Set E} (hs : 0 ∉ closure s) :
    IntegrableOn (fun z => 1 + ‖z‖) (s ∩ {z | |⟪u, z⟫| ≤ a}) (Λ E) := by
  have hm : MeasurableSet {z : E | |⟪u, z⟫| ≤ a} :=
    measurableSet_le (by fun_prop) measurable_const
  simpa only [IntegrableOn, Measure.restrict_restrict' hm]
    using (slab_calls hu a).integrable_linear hs

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
public theorem away_inner {a : ℝ} (ha : 0 < a) (u : E) :
    0 ∉ closure {z : E | a ≤ |⟪u, z⟫|} := by
  rw [(isClosed_le continuous_const (by fun_prop)).closure_eq]
  simpa

private abbrev strip (u : E) (a b : ℝ) := {z : E | |⟪u, z⟫| ∈ Ioo a b}

private theorem norm_int (hu : u ≠ 0) (ha : 0 < a) :
    IntegrableOn (fun z => ‖z‖) (strip u a b) (Λ E) := by
  have hi := (linear hu b (away_inner ha u)).mono_set (s := strip u a b)
    (fun z hz => ⟨hz.1.le, hz.2.le⟩)
  refine hi.integrable.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  simp

omit [FiniteDimensional ℝ E] in
public theorem supp_integrable {μ : Measure E} (hn : Integrable (fun z => ‖z‖) μ)
    (s : Finset E) : Integrable (suppFun s) μ := by
  let r := ∑ v ∈ s, ‖v‖
  have hr : 0 ≤ r := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hb : ∀ x ∈ s, ‖x‖ ≤ r := fun _ hx => Finset.single_le_sum
    (f := fun v => ‖v‖) (fun _ _ => norm_nonneg _) hx
  exact (hn.mul_const r).mono' (continuous_suppFun s).aestronglyMeasurable
    (ae_of_all _ fun z => abs_suppFun_le hr hb z)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem ray (ha : 0 < a) (h : a ≤ b) (s : Finset E) {z : E} (hz : 0 < |⟪u, z⟫|) :
    (∫ t : ℝ in Ioi 0, (strip u a b).indicator (suppFun s) (t⁻¹ • z)) =
      log (b/a) * suppFun s z := by
  let x := |⟪u, z⟫|
  have hx : 0 < x := hz
  have hb := ha.trans_le h
  have he (t : ℝ) (ht' : t ∈ Ioi 0) :
      (strip u a b).indicator (suppFun s) (t⁻¹ • z) =
        (Ioo (x/b) (x/a)).indicator (fun t => t⁻¹ * suppFun s z) t := by
    have ht := mem_Ioi.mp ht'
    simp only [indicator, strip, mem_ofPred, mem_Ioo]
    rw [real_inner_smul_right, abs_mul, abs_of_pos (by positivity),
      ← div_eq_inv_mul, suppFun_smul _ (by positivity)]
    simp only [x, lt_div_iff₀ ht, div_lt_iff₀ ht, div_lt_iff₀ hb, lt_div_iff₀ ha,
      mul_comm t b, mul_comm t a, and_comm]
  rw [setIntegral_congr_fun measurableSet_Ioi he, setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right (by intro t ht; exact lt_trans (by positivity) ht.1),
    integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by gcongr),
    integral_inv_of_pos (by positivity) (by positivity),
    show (x/a)/(x/b) = b/a by field_simp]

private theorem width (hu : u ≠ 0) (ha : 0 < a) (h : a ≤ b) (s : Finset E) :
    (∫ z in strip u a b, suppFun s z ∂Λ E) =
      log (b/a) * meanWidth s := by
  have : Nontrivial E := ⟨u, 0, hu⟩
  have hm : MeasurableSet (strip u a b) := measurableSet_Ioo.preimage (by fun_prop)
  have hi : Integrable ((strip u a b).indicator (suppFun s)) (Λ E) :=
    (integrable_indicator_iff hm).mpr (supp_integrable (norm_int hu ha) s)
  rw [Λ_eq_gaussian, integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top] at hi
  have hp : Measurable (fun x : ℝ × E => x.1⁻¹ • x.2) := by fun_prop
  rw [← integral_indicator hm, Λ_eq_gaussian, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_map hp.aemeasurable hi.1,
    integral_prod_symm _ (by exact hi.comp_aemeasurable hp.aemeasurable),
    meanWidth_eq, mul_left_comm (log _), ← integral_const_mul (log _)]
  congr 1
  exact integral_congr_ae ((ae_gauss_pos hu).mono fun _ hz => ray ha h s hz)

public theorem slab_law (hu : u ≠ 0) : SlabLaw u where
  integrable_linear := linear hu
  width := width hu
  integrable_norm := norm_int hu
  integrable_supp ha := supp_integrable (norm_int hu ha)
  integrable_call v a _ hc := slab_calls hu a v hc
  call_le hun v a c ha hc := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_integral_eq_lintegral_ofReal (by exact slab_calls hu a v hc)
      (by exact ae_of_all _ fun _ => le_max_right ..)]
    exact slab_lcall hun v ha hc

end OAI.NumberTheory.Langlands.Bose
