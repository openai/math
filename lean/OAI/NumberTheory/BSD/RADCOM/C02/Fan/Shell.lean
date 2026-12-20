module

public import OAI.NumberTheory.RankCircuits.Momentum.Defs
import OAI.NumberTheory.RankCircuits.DeskTheory.Gaussian

/-!
# Momentum shells by Gaussian content
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits.DeskTheory.Proof

namespace OAI.NumberTheory.BSD.RADCOM.Fan
open Set MeasureTheory Filter ProbabilityTheory Real OAI.NumberTheory.RankCircuits.Momentum
open scoped RealInnerProductSpace ENNReal

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

local notation "c₀" => Real.sqrt (2 * Real.pi)

private lemma radial_integral {H a b d : ℝ} {f : ℝ → ℝ} (hH : 0 < H)
    (ha : 0 < a) (hb : a ≤ b)
    (hf : ∀ t, 0 < t → f t = (Ioo (H/b) (H/a)).indicator (fun u => d * u⁻¹) t) :
    IntegrableOn f (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), f t) = d * Real.log (b/a) := by
  have hb' := ha.trans_le hb
  have le : H / b ≤ H / a := div_le_div_of_nonneg_left hH.le ha hb
  have hz : 0 ∉ uIcc (H/b) (H/a) := by
    rw [uIcc_of_le le]; exact fun h => (div_pos hH hb').not_ge h.1
  have sub : Ioo (H/b) (H/a) ⊆ Ioi 0 := fun _ h => (div_pos hH hb').trans h.1
  constructor
  · refine IntegrableOn.congr_fun ?_ (fun t ht => (hf t ht).symm) measurableSet_Ioi
    rw [integrableOn_indicator_iff measurableSet_Ioo, inter_eq_self_of_subset_left sub]
    apply Integrable.const_mul
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le le).mp
    exact intervalIntegrable_inv_iff.mpr (.inr hz)
  · rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => hf t ht),
      setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right sub,
      integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le le, integral_inv hz,
      show (H/a)/(H/b) = b/a by field_simp]


/-- Integrate any measurable Gaussian-integrable degree-one homogeneous function
over an axial shell in the momentum measure. -/
theorem shell_integral {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) {r : X} (hr : r ≠ 0)
    {S : Set X} (hS : S = {x | |⟪r, x⟫| ∈ Ioo a b})
    {f : X → ℝ} (mf : Measurable f) (ig : Integrable f (stdGaussian X))
    (hm : ∀ (t : ℝ), 0 < t → ∀ x, f (t • x) = t * f x) :
    IntegrableOn f S (Λ X) ∧
    ∫ x in S, f x ∂(Λ X) =
      Real.log (b/a) * (c₀ * ∫ x, f x ∂(stdGaussian X)) := by
  have Smeas : MeasurableSet S := hS ▸ (measurableSet_Ioo.preimage (by fun_prop))
  have Ssub : S ⊆ {0}ᶜ := by
    rw [hS]
    rintro _ hx rfl
    simpa [ha.not_gt] using hx.1
  rw [Λ, IntegrableOn, Measure.restrict_restrict Smeas,
    inter_eq_self_of_subset_left Ssub]
  let D : X × ℝ → X := fun p => scaleInv p.2 • p.1
  have dm : Measurable D := by unfold D scaleInv; fun_prop
  let g := fun (p : X × ℝ) => S.indicator f (D p)
  have gm : Measurable g := (mf.indicator Smeas).comp dm
  let ν := volume.restrict (Ioi (0:ℝ))
  have hc : 0 < c₀ := by positivity
  have hb' := ha.trans_le hb
  have slices : ∀ᵐ x ∂(stdGaussian X),
      Integrable (fun t => g (x,t)) ν ∧
      (∫ t, g (x,t) ∂ν) = (c₀ * f x) * Real.log (b/a) ∧
      (∫ t, ‖g (x,t)‖ ∂ν) = ‖c₀ * f x‖ * Real.log (b/a) := by
    filter_upwards [Gaussian.projection_ae hr] with x hx
    let H := c₀ * |⟪r, x⟫|
    have hH : 0 < H := mul_pos hc (abs_pos.mpr hx)
    have point (t : ℝ) (ht : 0 < t) : g (x,t) =
        (Ioo (H/b) (H/a)).indicator (fun u => (c₀ * f x) * u⁻¹) t := by
      have hp : 0 < scaleInv t := div_pos hc ht
      have ee : D (x,t) ∈ S ↔ t ∈ Ioo (H/b) (H/a) := by
        rw [hS, mem_ofPred_eq]
        change |⟪r, scaleInv t • x⟫| ∈ _ ↔ _
        rw [real_inner_smul_right, abs_mul, abs_of_pos hp,
          show scaleInv t * |⟪r, x⟫| = H/t by unfold scaleInv H; ring,
          mem_Ioo, mem_Ioo, div_lt_iff₀ ht, lt_div_iff₀ ht,
          lt_div_iff₀ ha, div_lt_iff₀ hb', mul_comm a, mul_comm b, and_comm]
      unfold g
      by_cases h : t ∈ Ioo (H/b) (H/a)
      · rw [indicator_of_mem (ee.mpr h), indicator_of_mem h]
        change f (scaleInv t • x) = _
        rw [hm _ hp, scaleInv]
        ring
      · rw [indicator_of_notMem (mt ee.mp h), indicator_of_notMem h]
    obtain ⟨hi,he⟩ := radial_integral hH ha hb point
    refine ⟨hi,he,(radial_integral hH ha hb ?_).2⟩
    intro t ht
    rw [point t ht]
    by_cases h : t ∈ Ioo (H/b) (H/a)
    · rw [indicator_of_mem h, indicator_of_mem h, norm_mul, norm_inv, Real.norm_of_nonneg ht.le]
    · rw [indicator_of_notMem h, indicator_of_notMem h, norm_zero]
  have igg : Integrable g ((stdGaussian X).prod ν) := by
    rw [integrable_prod_iff gm.aestronglyMeasurable]
    exact ⟨slices.mono fun _ h => h.1,
      ((ig.const_mul c₀).norm.mul_const (Real.log (b/a))).congr
        (slices.mono fun _ h => h.2.2.symm)⟩
  constructor
  · exact (integrable_indicator_iff Smeas).mp
      ((integrable_map_measure (mf.indicator Smeas).aestronglyMeasurable dm.aemeasurable).mpr igg)
  · rw [← integral_indicator Smeas, integral_map dm.aemeasurable
      (mf.indicator Smeas).aestronglyMeasurable,
      integral_prod g igg, integral_congr_ae (slices.mono fun _ h => h.2.1),
      integral_mul_const, integral_const_mul, mul_comm]


lemma gauss_posPart_inner (u : X) :
    c₀ * (∫ x, ⟪u, x⟫⁺ ∂(stdGaussian X)) = ‖u‖ := by
  classical
  simpa only [Gaussian.width_eq, Gaussian.ins (Finset.singleton_nonempty _),
    Gaussian.support_one, inner_zero_left, dist_zero_right, posPart_def] using Gaussian.width_pair u 0

lemma shell_posPart_inner {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) {r : X} (hr : r ≠ 0)
    {S : Set X} (hS : S = {x | |⟪r, x⟫| ∈ Ioo a b}) (u : X) :
    IntegrableOn (fun x => ⟪u, x⟫⁺) S (Λ X) ∧
    (∫ x in S, ⟪u, x⟫⁺ ∂(Λ X)) = Real.log (b/a) * ‖u‖ := by
  rw [← gauss_posPart_inner]
  refine shell_integral ha hb hr hS (by fun_prop) (Gaussian.integ u).pos_part ?_
  intro t ht x
  rw [real_inner_smul_right, posPart_def, posPart_def, mul_max_of_nonneg _ _ ht.le, mul_zero]


lemma integrableOn_shell_norm {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) {r : X} (hr : r ≠ 0)
    {S : Set X} (hS : S = {x | |⟪r, x⟫| ∈ Ioo a b}) :
    IntegrableOn (fun x => ‖x‖) S (Λ X) := by
  refine (shell_integral ha hb hr hS (by fun_prop) IsGaussian.integrable_id.norm ?_).1
  intro t ht x; simp [norm_smul, abs_of_pos ht]

end OAI.NumberTheory.BSD.RADCOM.Fan
