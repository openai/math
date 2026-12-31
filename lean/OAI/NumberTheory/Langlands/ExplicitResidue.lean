module

public import OAI.NumberTheory.Langlands.EulerData.ResidueTheory.ResidueAPI
import OAI.NumberTheory.Langlands.EulerAnalytic
import OAI.NumberTheory.Langlands.Explicit.Returns
import OAI.Analysis.Langlands.LaplaceVerticalStrips
import OAI.Analysis.Langlands.LaplaceInterpolation

/-!
# Divisor readout
-/

noncomputable section

open Complex Filter Set MeasureTheory
open scoped Topology Classical ContDiff

namespace OAI.NumberTheory.Langlands
namespace Explicit

open Analysis.Langlands

lemma HalfBound.sub {F G} (hf : HalfBound F) (hg : HalfBound G) :
    HalfBound (fun y ↦ F y - G y) where
  measurable := hf.measurable.sub hg.measurable
  bounded := by
    obtain ⟨A,hA⟩ := hf.bounded
    obtain ⟨B,hB⟩ := hg.bounded
    exact ⟨A+B, fun y ↦ (norm_sub_le _ _).trans (add_le_add (hA y) (hB y))⟩
  vanishes := (hf.vanishes.and hg.vanishes).mono fun y ⟨h,g⟩ ↦ by simp [h,g]

lemma HalfBound.continuous_laplace {F} (hf : HalfBound F)
    (hv : ∀ᶠ y in atTop, F y = 0) : Continuous (laplace F) := by
  have hr : HalfBound (fun y ↦ F (-y)) := by
    obtain ⟨A,hA⟩ := hf.bounded
    exact ⟨hf.measurable.comp measurable_neg,⟨A,fun y ↦ hA _⟩,
      tendsto_neg_atBot_atTop.eventually hv⟩
  have hi (z : ℂ) : LaplaceIntegrable F z := by
    rcases lt_trichotomy z.re 0 with h | h | h
    · exact hf.laplaceIntegrable h
    · exact (hf.laplaceIntegrable (z := -1) (by simp)).of_mem_Icc
        (laplaceIntegrable_comp_neg.mp (hr.laplaceIntegrable (z := -1) (by simp))) (by simp [h])
    · simpa using laplaceIntegrable_comp_neg.mp (hr.laplaceIntegrable (z := -z) (by simpa))
  exact continuous_iff_continuousAt.mpr fun _ ↦
    (Analysis.Langlands.analyticAt_laplace (.of_forall hi)).continuousAt

lemma HalfBound.abel {F : ℝ → ℂ} (hf : HalfBound F) {c : ℝ → ℂ}
    (hc : Summable c) (he : F =ᶠ[atTop] expSeries c) (t : ℝ) :
    Tendsto (fun σ : ℝ ↦ (σ : ℂ) * laplace F (-(σ+I*t))) (𝓝[>] 0) (𝓝 (c t)) := by
  let G := (Ioi (0:ℝ)).indicator (expSeries c)
  have hg : HalfBound G := by
    refine ⟨(expSeries.uniformContinuous hc).continuous.measurable.indicator measurableSet_Ioi,
      ⟨_, fun y ↦ (norm_indicator_le_norm_self _ _).trans (expSeries.norm_le hc y)⟩,
      (eventually_le_atBot _).mono fun y hy ↦ indicator_of_notMem (not_lt.mpr hy) _⟩
  have h1 : Continuous (laplace (fun y ↦ F y - G y)) :=
    (hf.sub hg).continuous_laplace (by
      filter_upwards [he,eventually_gt_atTop 0] with y h hy
      simp [G,h,hy])
  have h2 : Tendsto (fun σ : ℝ ↦ (σ : ℂ) * laplace (fun y ↦ F y - G y) (-(σ+I*t)))
      (𝓝[>] 0) (𝓝 0) := by
    have h3 : Continuous (fun σ : ℝ ↦ (σ : ℂ) * laplace (fun y ↦ F y - G y) (-(σ+I*t))) := by
      exact continuous_ofReal.mul (h1.comp ((continuous_ofReal.add_const (I*t)).neg))
    simpa using (h3.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [← zero_add (c t)]
  refine (h2.add (expSeries.tendsto_abel hc t)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have e (z : ℂ) : laplace G z = ∫ y : ℝ in Ioi 0, exp (z*y) * expSeries c y := by
    rw [laplace, ← integral_indicator measurableSet_Ioi]
    congr 1
    funext y
    by_cases hy : y ∈ Ioi (0:ℝ) <;> simp [G,hy]
  have hn : (-(σ+I*t)).re < 0 := by simpa using hσ
  rw [laplace_sub (hf.laplaceIntegrable hn) (hg.laplaceIntegrable hn), e]
  ring

lemma Splits.readout {c : ℝ → ℂ} {r : ℂ → ℂ}
    (h : Splits (expSeries c) r) (hc : Summable c) (z : ℂ) :
    r z = if z.re = 0 then c z.im else 0 := by
  obtain ⟨F,G,e,hB⟩ := h.bandCondition ⟨_,.of_forall (expSeries.norm_le hc)⟩
    ⟨_,.of_forall (expSeries.norm_le hc)⟩
  split
  next hz =>
    have he : F =ᶠ[atTop] expSeries c := by
      filter_upwards [tendsto_neg_atTop_atBot.eventually hB.left.vanishes] with y hy
      rw [e,hy,add_zero]
    have := tendsto_nhds_unique (hB.jump.tendsto_residue z.im) (hB.right.abel hc he z.im)
    rwa [show I * z.im = z by apply Complex.ext <;> simp [hz]] at this
  next hz => exact hB.jump.residue_eq_zero hz

lemma simple_centeredNeg (Λ : MerUnits) :
    SimpleMer Λ.centeredNeg (fun z ↦ -(Λ.ord (1/2 + z) : ℂ)) := by
  intro z
  obtain ⟨h,ha,he,hg⟩ := (Λ.translate (1/2)).logDeriv_removable z
  rw [MerUnits.ord_translate,add_comm] at he
  exact ⟨_,ha.neg,by simp [he], hg.mono fun w hw ↦ by
    simp only [MerUnits.centeredNeg,Pi.neg_apply, mul_neg]
    exact congrArg Neg.neg hw⟩

lemma readout {D : ExplicitData} {L Λ : MerUnits} (h : D.HasCompletion L Λ)
    {p : Multiset (ℂ × ℂ)} {w : ℝ → ℂ} (hw : SpectralWeight w)
    (he : ∀ f, Test f → D.trace f = polarTerm p f + spectralTerm w f)
    (z : ℂ) :
    -(Λ.ord (1/2 + z) : ℂ) =
      polarCoeff p z + if z.re = 0 then w z.im else 0 := by
  obtain ⟨f,hd,hc,-,h1⟩ := exists_laplace_eq isOpen_univ univ_nonempty z 1
  have hf : Test f := ⟨hd,hc⟩
  have hs := trace_polar_splits (p := p) h.witness (simple_centeredNeg Λ) hf
  have e : (fun y ↦ D.trace (slide f y) - polarTerm p (slide f y)) =
      expSeries (fun t ↦ w t * angFT f t) := by
    funext y
    rw [he _ (hf.slide y), add_sub_cancel_left]
    exact spectralTerm_translate ..
  rw [e] at hs
  have H := hs.readout (hw.summable hd hc) z
  rw [h1,mul_one,sub_eq_iff_eq_add'] at H
  rw [H]
  by_cases hz : z.re = 0
  · rw [angFT, show I * z.im = z by apply Complex.ext <;> simp [hz], h1, mul_one]
  · simp [hz]

end Explicit

public theorem EulerData.residueTheory : ResidueTheory where
  readout hc _ he p w hw trace z :=
    Explicit.readout (p := p) (w := w) (hc.explicit_hasCompletion he) hw (fun f hf ↦
      (explicit_trace _ hf.compact).trans (trace f hf.smooth hf.compact)) z

end OAI.NumberTheory.Langlands
