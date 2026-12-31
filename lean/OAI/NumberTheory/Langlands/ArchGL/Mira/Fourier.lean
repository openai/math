module

public import Mathlib.MeasureTheory.Function.L2Space
public import OAI.Analysis.Langlands.PairedFourierCoordinates
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import OAI.Analysis.Langlands.InversionAE
import OAI.Analysis.Langlands.PairSchwartz
import OAI.Analysis.Langlands.HilbRepGram

/-!
# Affine covariance in L² via Fourier transform

Preparations for the mirabolic restriction argument. We prove an L² Fourier isometry
for paired real spaces and its covariance under continuous affine pullback operators.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL.Mira

open Analysis.Langlands

open Filter Topology _root_.MeasureTheory
open scoped SchwartzMap InnerProductSpace ComplexConjugate

/-- Passing a relation on L²-functions to the closure. -/
lemma closed_rel {Ω V X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup V] [TopologicalSpace X] [FirstCountableTopology X]
    (f g : X → Lp V 2 μ) (hf : Continuous f) (hg : Continuous g) {L : Ω → Ω}
    (hL : Tendsto L (ae μ) (ae μ))
    (r : Ω → V → V) (hr : ∀ y, Continuous (r y)) :
    IsClosed {x | ∀ᵐ y ∂μ, g x y = r y (f x (L y))} := by
  apply isSeqClosed_iff_isClosed.mp
  intro x u hx hu
  obtain ⟨φ,hφ,hf'⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ((hf.tendsto _).comp hu)).exists_seq_tendsto_ae
  obtain ⟨ψ,hψ,hg'⟩ :=
    (tendstoInMeasure_of_tendsto_Lp
      (((hg.tendsto _).comp hu).comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
  have hm : ∀ᵐ y ∂μ, ∀ n, g (x n) y = r y (f (x n) (L y)) := ae_all_iff.mpr hx
  change ∀ᵐ y ∂μ, g u y = _
  filter_upwards [hL.eventually hf', hg', hm] with y hy hz h
  apply tendsto_nhds_unique hz
  exact (((hr y).tendsto _).comp (hy.comp hψ.tendsto_atTop)).congr
    (fun n => (h (φ (ψ n))).symm)

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]

private lemma map_linear (A : E ≃L[ℝ] E) :
    ∃ d : ℝ, 0 < d ∧ μ.map A = ENNReal.ofReal d • μ := by
  have h : LinearMap.det A.toLinearEquiv.toLinearMap ≠ 0 :=
    (LinearEquiv.coe_det A.toLinearEquiv) ▸ A.toLinearEquiv.det.ne_zero
  exact ⟨_, abs_pos.mpr (inv_ne_zero h), μ.map_linearMap_addHaar_eq_smul_addHaar h⟩

lemma ae_linear (A : E ≃L[ℝ] E) : Tendsto A (ae μ) (ae μ) := by
  obtain ⟨d,-,hd⟩ := map_linear μ A
  apply Measure.QuasiMeasurePreserving.tendsto_ae
  refine ⟨A.continuous.measurable, ?_⟩
  rw [hd]
  exact fun _ hs => by rw [Measure.smul_apply, hs, smul_zero]

lemma ae_affine (A : E ≃L[ℝ] E) (a : E) :
    Tendsto (fun x => A (x+a)) (ae μ) (ae μ) :=
  (ae_linear μ A).comp
    (measurePreserving_add_right μ a).quasiMeasurePreserving.tendsto_ae

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) [B.IsPerfPair]

private lemma plancherel {c : ℝ} (hc : PairNormalization B μ ν c) (f g : 𝓢(E,V)) :
    (∫ y, ⟪pairFT B μ f y, pairFT B μ g y⟫_ℂ ∂ν) =
      c * ∫ x, ⟪f x, g x⟫_ℂ ∂μ := by
  have hf (y) :
      VectorFourier.fourierIntegral Real.fourierChar μ (-B) f y = pairFT B μ f y := by
    simp only [VectorFourier.fourierIntegral, pairFT, LinearMap.neg_apply, neg_neg]
  have hg (x) :
      VectorFourier.fourierIntegral Real.fourierChar ν (-(-B).flip)
        (pairFT B μ g) x = (c : ℂ) • g x := by
    have he := hc.inversion_schwartz g (-x)
    simpa only [VectorFourier.fourierIntegral, pairFT, LinearMap.neg_apply,
      LinearMap.flip_apply, map_neg, neg_neg, Complex.coe_smul] using he
  have hb : Continuous (fun p : E × F => (-B) p.1 p.2) :=
    (((LinearMap.toContinuousLinearMap.toLinearMap.comp (-B)).continuous_of_finiteDimensional).comp
      continuous_fst).clm_apply continuous_snd
  have hi : Integrable (pairFT B μ g) ν := (pairFTCLM B μ g).integrable
  have h := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
    (μ := μ) (innerSL ℂ) Real.continuous_fourierChar hb f.integrable hi
  simpa only [innerSL_apply_apply, hf, hg, inner_smul_right, integral_const_mul] using h

variable (V) in
private lemma exists_fourier :
    ∃ (T : Lp V 2 μ →ₗᵢ[ℂ] Lp V 2 ν) (r : ℂ),
      ∀ f : 𝓢(E,V), ∀ᵐ y ∂ν, T (f.toLp 2 μ) y = r • pairFT B μ f y := by
  obtain ⟨c,hc⟩ := exists_pairNormalization B μ ν
  let r : ℂ := (Real.sqrt c : ℂ)⁻¹
  have hr : conj r * r * c = 1 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    simp only [r, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
      Real.sq_sqrt hc.pos.le, inv_mul_cancel₀ hc.pos.ne', Complex.ofReal_one]
  let g (f : 𝓢(E,V)) := r • (pairFTCLM B μ f).toLp 2 ν
  have h (f₁ f₂ : 𝓢(E,V)) :
      ⟪f₁.toLp 2 μ, f₂.toLp 2 μ⟫_ℂ = ⟪g f₁, g f₂⟫_ℂ := by
    unfold g
    rw [inner_smul_left, inner_smul_right, f₁.inner_toL2_toL2_eq _ μ,
      SchwartzMap.inner_toL2_toL2_eq _ _ ν,
      coe_pairFTCLM, coe_pairFTCLM, plancherel μ ν B hc,
      ← mul_assoc, ← mul_assoc, hr, one_mul]
  have hd : DenseRange (fun f : 𝓢(E,V) => f.toLp 2 μ) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  obtain ⟨T,hT⟩ := extend_gram _ g (hd.mono Submodule.subset_span) h
  refine ⟨T,r,fun f => ?_⟩
  rw [hT]
  filter_upwards [(pairFTCLM B μ f).coeFn_toLp 2 ν,
    Lp.coeFn_smul r ((pairFTCLM B μ f).toLp 2 ν)] with y hy hy'
  exact hy'.trans (congrArg (r • ·) hy)

local notation "ψ" => Real.fourierChar

omit [B.IsPerfPair] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
private lemma affine (f : 𝓢(E,V)) (A : E ≃L[ℝ] E) (C : F ≃L[ℝ] F)
    (hB : ∀ x y, B (A x) (C y) = B x y) (a : E) (S : V →L[ℂ] V)
    {d : ℝ} (hd : 0 < d) (hm : μ.map A = ENNReal.ofReal d • μ) (y : F) :
    pairFT B μ (fun x => S (f (A (x+a)))) y =
      ((d : ℂ) * ψ (-B a y)) • S (pairFT B μ f (C y)) := by
  let z (x : E) := (ψ (B x (C y)) : ℂ) • f x
  have hc : Continuous z := by
    have he := Real.continuous_fourierChar.comp (B.flip (C y)).continuous_of_finiteDimensional
    exact ((show Continuous (fun z : Circle => (z:ℂ)) by fun_prop).comp he).smul f.continuous
  have hi : Integrable z μ := by
    apply f.integrable.norm.mono' hc.aestronglyMeasurable
    filter_upwards with x
    simp [z, norm_smul]
  have h : (∫ x, S (z (A (x+a))) ∂μ) = (d : ℂ) • S (pairFT B μ f (C y)) := by
    rw [integral_add_right_eq_self (fun x => S (z (A x))) a,
      ← integral_map A.continuous.measurable.aemeasurable
        (show Continuous (fun x => S (z x)) from S.continuous.comp hc).aestronglyMeasurable,
      hm, integral_smul_measure, ENNReal.toReal_ofReal hd.le,
      S.integral_comp_comm hi, Complex.coe_smul]
    rfl
  rw [mul_comm, mul_smul, ← h, ← integral_smul]
  unfold pairFT
  refine integral_congr_ae (ae_of_all μ fun x => ?_)
  dsimp only
  rw [Circle.smul_def, show z _ = (ψ (B (A (x+a)) (C y)) : ℂ) • f (A (x+a)) from rfl,
    map_smul, smul_smul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, hB,
    map_add B, LinearMap.add_apply, add_left_comm, neg_add_cancel, add_zero]

variable (V) in
/-- L² Fourier isometry with covariance under continuous affine pullbacks. -/
lemma exists_fourier_affine :
    ∃ T : Lp V 2 μ →ₗᵢ[ℂ] Lp V 2 ν,
      ∀ (A : E ≃L[ℝ] E) (C : F ≃L[ℝ] F), (∀ x y, B (A x) (C y) = B x y) →
        ∃ d : ℝ, 0 < d ∧ ∀ (a : E) (S : V →L[ℂ] V) (U : Lp V 2 μ → Lp V 2 μ),
          Continuous U → (∀ f, ∀ᵐ x ∂μ, U f x = S (f (A (x+a)))) →
          ∀ f, ∀ᵐ y ∂ν, T (U f) y = ((d : ℂ) * ψ (-B a y)) • S (T f (C y)) := by
  obtain ⟨T,r,hT⟩ := exists_fourier μ ν V B
  refine ⟨T, fun A C hB => ?_⟩
  obtain ⟨d,hd,hm⟩ := map_linear μ A
  refine ⟨d, hd, fun a S U hc hU f => ?_⟩
  have h : DenseRange (fun g : 𝓢(E,V) => g.toLp 2 μ) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  induction f using h.induction_on with
  | hp =>
    exact closed_rel T (T ∘ U) T.continuous (T.continuous.comp hc) (ae_linear ν C)
      (fun y z => ((d : ℂ) * ψ (-B a y)) • S z) (fun _ => continuous_const.smul S.continuous)
  | ih g =>
    let g' := SchwartzMap.postcompCLM S
      (SchwartzMap.compSubConstCLM ℝ (-a) (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ A g))
    have hg : ⇑g' = fun x => S (g (A (x+a))) := by
      ext x
      rw [← sub_neg_eq_add]
      rfl
    have he : U (g.toLp 2 μ) = g'.toLp 2 μ := by
      apply Lp.ext
      filter_upwards [hU (g.toLp 2 μ), g'.coeFn_toLp 2 μ,
        (ae_affine μ A a).eventually (g.coeFn_toLp 2 μ)] with x hx hx' hx''
      rw [hx, hx', hx'', hg]
    rw [he]
    filter_upwards [hT g', (ae_linear ν C).eventually (hT g)] with y hy hy'
    rw [hy, hy', map_smul, hg, affine μ B g A C hB a S hd hm, smul_comm]

open scoped FourierTransform

omit [MeasurableSpace E] [BorelSpace E] in
lemma ae_zero {f : F → ℂ} (hf : Integrable f ν)
    (h : ∀ a, (∫ y, (ψ (-B a y) : ℂ) * f y ∂ν) = 0) :
    ∀ᵐ y ∂ν, f y = 0 := by
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ F))
  obtain ⟨e⟩ : Nonempty (F ≃L[ℝ] H) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp [H])
  obtain ⟨d, hd⟩ := exists_dual_coords B.flip e
  obtain ⟨c, hc, hm⟩ := exists_map_eq_smul_volume e ν
  let g := f ∘ e.symm
  have he := e.toHomeomorph.measurableEmbedding
  change MeasurableEmbedding e at he
  have he' (y) : g (e y) = f y := by simp [g]

  change ν.map e = (c : ENNReal) • volume at hm
  have hc' : (c : ENNReal) ≠ 0 := by positivity
  have hg : Integrable g := by
    rw [← integrable_smul_measure hc' ENNReal.coe_ne_top, ← hm, he.integrable_map_iff,
      show g ∘ e = f from funext he']
    exact hf
  have hF : 𝓕 g = 𝓕 (0 : H → ℂ) := by
    funext z
    obtain ⟨a,rfl⟩ := d.surjective z
    have h0 : (∫ v, ψ (-⟪v,d a⟫_ℝ) • g v ∂(ν.map e)) = 0 := by
      rw [he.integral_map]
      simp_rw [← hd, he']
      exact h a
    rw [hm, integral_smul_measure, ENNReal.coe_toReal, smul_eq_zero] at h0
    rw [Real.fourier_eq, h0.resolve_left (by positivity), Real.fourier_eq]
    simp
  have h0 : ∀ᵐ v ∂(ν.map e), g v = 0 := by
    rw [hm, ae_iff, Measure.smul_apply]
    have hz : ∀ᵐ v ∂volume, g v = 0 :=
      ae_eq_of_fourier_eq hg (integrable_zero ..) hF
    rw [ae_iff.mp hz, smul_zero]
  simpa only [he.ae_map_iff, he'] using h0

end OAI.NumberTheory.Langlands.ArchGL.Mira
