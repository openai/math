module

public import OAI.LieTheory.Langlands.DominatedLeftJets.Integral
public import OAI.LieTheory.Langlands.Jet
public import OAI.Analysis.Langlands.ConvDef
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.Integral

/-!
# Smoothing by convolution
-/

@[expose] public section

noncomputable section

open scoped ContDiff
open Filter Topology

namespace OAI.LieTheory.Langlands

open Analysis.Langlands NumberTheory.Langlands

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n m : WithTop ℕ∞}

open _root_.MeasureTheory
open scoped Pointwise

variable [IsMatrixLie G] [MeasurableSpace G] [BorelSpace G]
variable {f : G → E} {μ : Measure G}

/-- Domination for convolution by locally integrable data. -/
lemma dominatedLeftJets_conv (hf : IsC n f) (hs : HasCompactSupport f)
    {L : G → E →L[ℝ] F} (hL : LocallyIntegrable L μ) :
    DominatedLeftJets μ n (fun a y => L a (f (a⁻¹ * y))) where
  isC := Eventually.of_forall fun a => (hf.comp_mul_left a⁻¹).clm (L a)
  measurable g := by
    have hm : AEStronglyMeasurable (fun a => f (a⁻¹ * g)) μ :=
      (hf.continuous.comp (continuous_inv.mul continuous_const)).aestronglyMeasurable
    have hc : Continuous (fun p : (E →L[ℝ] F) × E => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hc.comp_aestronglyMeasurable (hL.aestronglyMeasurable.prodMk hm)
  bound d hd g := by
    obtain ⟨s, hsc, hsg⟩ := exists_compact_mem_nhds g
    let t := s * (tsupport f)⁻¹
    have ht : IsCompact t := hsc.mul (show IsCompact (tsupport f) from hs).inv
    let c := smoothNorm d f
    refine ⟨s, hsg, (fun a => ‖t.indicator L a‖ * c),
      ((hL.integrableOn_isCompact ht).integrable_indicator ht.measurableSet).norm.mul_const _,
      Eventually.of_forall fun a y hy i hi => ?_⟩
    have hfd := hf.of_le hd
    rw [leftJet_clm ((hfd.of_nat_le hi).comp_mul_left _), leftJet_comp_mul_left]
    refine ((L a).norm_compContinuousMultilinearMap_le _).trans ?_
    by_cases hx : a⁻¹ * y ∈ tsupport f
    · have ha : a ∈ t := by
        have hinv : (a⁻¹ * y)⁻¹ ∈ (tsupport f)⁻¹ := by simpa
        exact ⟨y, hy, _, hinv, by simp⟩
      dsimp only
      rw [Set.indicator_of_mem ha]
      exact mul_le_mul_of_nonneg_left (norm_leftJet_le_smoothNorm hfd hs hi _)
        (norm_nonneg _)
    · rw [leftJet_eq_zero hx, norm_zero, mul_zero]
      exact mul_nonneg (norm_nonneg _) (smoothNorm_nonneg ..)

section Measure
variable [IsFiniteMeasureOnCompacts μ]

lemma dominatedLeftJets_measConv (hf : IsC n f) (hs : HasCompactSupport f) :
    DominatedLeftJets μ n (fun a y => f (a⁻¹ * y)) :=
  dominatedLeftJets_conv hf hs (L := fun _ => .id ℝ E)
    continuous_const.locallyIntegrable

lemma IsC.measConv (hf : IsC n f) (hs : HasCompactSupport f) (hn : n ≠ ω) :
    IsC n (measConv μ f) :=
  (dominatedLeftJets_measConv hf hs).isC_integral hn

lemma Smooth.measConv (hf : Smooth f) (hs : HasCompactSupport f) :
    Smooth (Analysis.Langlands.measConv μ f) :=
  IsC.measConv hf hs (by simp)

lemma leftJet_measConv (hf : IsC n f) (hs : HasCompactSupport f)
    {i : ℕ} (hi : i ≤ n) (g : G) :
    leftJet i (measConv μ f) g = measConv μ (leftJet i f) g := by
  simpa only [measConv, leftJet_comp_mul_left] using!
    (dominatedLeftJets_measConv (μ := μ) hf hs).leftJet_integral hi g

end Measure

omit [Group G] [IsMatrixLie G] [BorelSpace G] in
private lemma loc_clm {f : G → E} (hf : LocallyIntegrable f μ) (L : E →L[ℝ] F) :
    LocallyIntegrable (fun a => L (f a)) μ := by
  intro x
  obtain ⟨s, hs, h⟩ := hf x
  exact ⟨s, hs, L.integrable_comp h⟩

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {u v : G → A}

lemma dominatedLeftJets_mulConv (hu : LocallyIntegrable u μ)
    (hv : IsC n v) (hs : HasCompactSupport v) :
    DominatedLeftJets μ n (fun a y => u a * v (a⁻¹ * y)) :=
  dominatedLeftJets_conv hv hs (loc_clm hu (ContinuousLinearMap.mul ℝ A))

lemma IsC.mulConv_right (hv : IsC n v) (hs : HasCompactSupport v)
    (hu : LocallyIntegrable u μ) (hn : n ≠ ω) :
    IsC n (mulConv μ u v) :=
  (dominatedLeftJets_mulConv hu hv hs).isC_integral hn

lemma Smooth.mulConv_right (hv : Smooth v) (hs : HasCompactSupport v)
    (hu : LocallyIntegrable u μ) :
    Smooth (mulConv μ u v) :=
  IsC.mulConv_right hv hs hu (by simp)

lemma leftJet_mulConv {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {u v : G → 𝕜} (hu : LocallyIntegrable u μ) (hv : IsC n v)
    (hs : HasCompactSupport v) {i : ℕ} (hi : i ≤ n) (g : G) :
    leftJet i (mulConv μ u v) g = ∫ a, u a • leftJet i v (a⁻¹ * g) ∂μ := by
  refine ((dominatedLeftJets_mulConv hu hv hs).leftJet_integral hi g).trans ?_
  congr 1
  funext a
  exact (leftJet_const_smul ((hv.of_le hi).comp_mul_left a⁻¹) (u a) g).trans
    (by rw [leftJet_comp_mul_left])

variable [μ.IsMulLeftInvariant] [μ.IsInvInvariant]

lemma IsC.mulConv_left (hu : IsC n u) (hs : HasCompactSupport u)
    (hv : LocallyIntegrable v μ) (hn : n ≠ ω) :
    IsC n (mulConv μ u v) := by
  have hi : LocallyIntegrable (fun a => v a⁻¹) μ := by
    intro x
    obtain ⟨s, hs, h⟩ := hv x⁻¹
    exact ⟨_, continuous_inv.continuousAt.preimage_mem_nhds hs,
      ((Measure.measurePreserving_inv μ).integrableOn_comp_preimage
        (Homeomorph.inv G).measurableEmbedding).2 h⟩
  have hk : IsC n (fun x => ∫ a, u ((a⁻¹ * x)⁻¹) * v a⁻¹ ∂μ) :=
    (dominatedLeftJets_conv hu.comp_inv (hs.comp_homeomorph (Homeomorph.inv G))
      (loc_clm hi (ContinuousLinearMap.mul ℝ A).flip)).isC_integral hn
  have he : mulConv μ u v = fun x => ∫ a, u ((a⁻¹ * x⁻¹)⁻¹) * v a⁻¹ ∂μ := by
    funext x
    rw [mulConv, ← integral_mul_left_eq_self _ x]
    simp
  rw [he]
  exact hk.comp_inv

lemma Smooth.mulConv_left (hu : Smooth u) (hs : HasCompactSupport u)
    (hv : LocallyIntegrable v μ) :
    Smooth (mulConv μ u v) :=
  IsC.mulConv_left hu hs hv (by simp)

end OAI.LieTheory.Langlands
