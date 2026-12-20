module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Div
public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Hess
public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Lip
import OAI.NumberTheory.BSD.RADCOM.C10.Var.DivLip
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Slicing first-order inequalities over generic Hessian filters
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Slice
open Set Filter Topology MeasureTheory
open DivBound

variable {D : Type} [Finite D] {U : Ultrafilter (HMat D)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set E}

local notation "𝕌" => (U : Filter (HMat D))


open TopologicalSpace in
lemma ae_diff (f : E → ℝ) [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, LipAt f x → DifferentiableAt ℝ f x := by
  let S := {t ∈ countableBasis E | ∃ K, LipschitzOnWith K f t}
  have hb := isBasis_countableBasis E
  have h : ∀ᵐ x ∂μ, ∀ t ∈ S, x ∈ t → DifferentiableAt ℝ f x := by
    refine (ae_ball_iff ((countable_countableBasis E).mono (sep_subset _ _))).mpr ?_
    rintro t ⟨ht, K, hK⟩
    filter_upwards [hK.ae_differentiableWithinAt_of_mem] with x hx ht'
    exact (hx ht').differentiableAt ((hb.isOpen ht).mem_nhds ht')
  filter_upwards [h] with x hx
  rintro ⟨s, hs, K, hK⟩
  obtain ⟨t, ht, hxt, hts⟩ := hb.mem_nhds_iff.mp hs
  exact hx t ⟨ht, K, hK.mono hts⟩ hxt

lemma ae_joint (hU : Hess.Generic U) (f : HMat D × E → ℝ) :
    ∀ᶠ Z in 𝕌, ∀ [MeasurableSpace E] [BorelSpace E]
      (μ : Measure E) [μ.IsAddHaarMeasure],
      ∀ᵐ p ∂μ, LipAt f (Z, p) → DifferentiableAt ℝ f (Z, p) := by
  borelize (HMat D) E
  let ν : Measure E := Measure.addHaar
  let σ : Measure (HMat D) := Measure.addHaar
  have h := (Measure.ae_ae_of_ae_prod (ae_diff f (σ.prod ν))).filter_mono (hU.haar σ)
  filter_upwards [h] with Z hZ
  intro m b μ hm
  have hm' : m = borel E := BorelSpace.measurable_eq
  subst m
  exact hZ.filter_mono (Measure.absolutelyContinuous_isAddHaarMeasure μ ν).ae_le


variable {I : Type*} [Fintype I]
  {δ g : I → HMat D × E → ℝ}
  {φ ψ : HMat D × E → ℝ}
  {v : I → E}
  {wind : E → E}
  {Y : HMat D} {c : ℝ}

/-- A first-order upper bound on each step, at differentiability points,
leads to a divergence bound costing the sum minus the common drift of
the telescope. Limits along `U` allowed (step values locally Lipschitz,
costs merely continuous on slices). -/
lemma bound (hU : Hess.Generic U)
    {g₀ : I → E → ℝ} {ψ₀ : E → ℝ}
    (hlip : ∀ i, ∀ᶠ Z in 𝓝 0, ∀ p ∈ Ω, LipAt (δ i) (Z, p))
    (hsum : ∀ᶠ Z in 𝕌, ∀ p ∈ Ω, (fun q => ∑ i, δ i q) =ᶠ[𝓝 (Z, p)] φ)
    (hdrift : ∀ᶠ Z in 𝕌, ∀ p ∈ Ω,
      fderiv ℝ φ (Z, p) (Y, wind p) - c * φ (Z, p) = ψ (Z, p))
    (h : ∀ i, ∀ᶠ Z in 𝕌, ∀ p ∈ Ω, DifferentiableAt ℝ (δ i) (Z, p) →
      fderiv ℝ (δ i) (Z, p) (Y, wind p + v i) - c * δ i (Z, p) ≤ g i (Z, p))
    (hψ : ∀ᶠ Z in 𝕌, ContinuousOn (fun p => ψ (Z, p)) Ω)
    (hg : ∀ i, ∀ᶠ Z in 𝕌, ContinuousOn (fun p => g i (Z, p)) Ω)
    (hψ₀ : ∀ p ∈ Ω, Tendsto ψ (𝕌 ×ˢ 𝓝 p) (𝓝 (ψ₀ p)))
    (hg₀ : ∀ i, ∀ p ∈ Ω, Tendsto (g i) (𝕌 ×ˢ 𝓝 p) (𝓝 (g₀ i p))) :
    DivBound Ω (fun p => ∑ i, δ i (0, p) • v i) (fun p => (∑ i, g₀ i p) - ψ₀ p) := by
  suffices hslice : ∀ᶠ Z in 𝕌, DivBound Ω (fun p => ∑ i, δ i (Z, p) • v i)
      (fun p => (∑ i, g i (Z, p)) - ψ (Z, p)) by
    apply of_tendsto hslice
    · intro p hp
      have hz : (𝕌 ×ˢ 𝓝[Ω] p) ≤ 𝓝 ((0 : HMat D), p) := by
        rw [nhds_prod_eq]
        exact prod_mono hU.near nhdsWithin_le_nhds
      refine tendsto_finsetSum _ fun i _ => ?_
      exact (((hlip i).self_of_nhds p hp).continuousAt.tendsto.mono_left hz).smul
        tendsto_const_nhds
    · exact fun p hp => ((tendsto_finsetSum _ fun i _ => hg₀ i p hp).sub
        (hψ₀ p hp)).mono_left (prod_mono le_rfl nhdsWithin_le_nhds)
  filter_upwards [
    (eventually_all.mpr hlip).filter_mono hU.near, hsum, hdrift,
    eventually_all.mpr h, hψ, eventually_all.mpr hg,
    eventually_all.mpr fun i => ae_joint hU (δ i)]
    with Z hl hsum hdrift h hψ hg hae
  refine of_ae ?_ ((continuousOn_finsetSum _ fun i _ => hg i).sub hψ) ?_
  · exact LipAt.locallyLipschitzOn fun p hp => LipAt.sum fun i _ =>
      ((hl i p hp).comp_of_eq ((LipAt.const Z).prodMk LipAt.id) rfl).smul (.const _)
  intro _ _ μ hμ
  filter_upwards [eventually_all.mpr fun i => hae i μ] with p hae hp'
  have hp := interior_subset hp'
  have hd (i) := hae i (hl i p hp)
  have ht : HasDivAt (fun x => ∑ i, δ i (Z, x) • v i)
      (∑ i, fderiv ℝ (δ i) (Z, p) (0, v i)) p := by
    refine HasDivAt.sum fun i _ => ?_
    exact HasDivAt.rankOne ((hd i).hasFDerivAt.comp p (hasFDerivAt_prodMk_right Z p)) (v i)
  rw [ht.trace, ← hdrift p hp, ← (hsum p hp).fderiv_eq, ← (hsum p hp).eq_of_nhds,
    fderiv_fun_sum fun i _ => hd i, sum_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := h i p hp (hd i)
  rw [show (Y, wind p + v i) = (Y, wind p) + (0, v i) by simp, map_add] at hi
  linarith only [hi]

end OAI.NumberTheory.BSD.RADCOM.C10.Slice
