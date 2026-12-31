module

public import OAI.Analysis.Langlands.PairSchwartz
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.Holder

/-!
# Pairing Fourier transform and L²
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory
open scoped Real

namespace OAI.Analysis.Langlands

open scoped SchwartzMap ComplexInnerProductSpace

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
  {μ : Measure E} {ν : Measure F}

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]


omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
lemma continuous_pairForm : Continuous (fun z : E × F ↦ B z.1 z.2) := by
  let C := (LinearMap.toContinuousLinearMap.toLinearMap.comp B).toContinuousLinearMap
  exact (C.continuous.comp continuous_fst).clm_apply continuous_snd

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F] in
lemma pairFT_eq_vector (f : E → V) :
    pairFT B μ f = VectorFourier.fourierIntegral Real.fourierChar μ (-B) f := by
  funext y
  simp [pairFT, VectorFourier.fourierIntegral]

omit [MeasurableSpace F] [BorelSpace F] in
lemma continuous_pairFT {f : E → V} (hf : Integrable f μ) : Continuous (pairFT B μ f) := by
  rw [pairFT_eq_vector]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (continuous_pairForm _) hf

variable [CompleteSpace V]

lemma integral_pairFT_smul [SigmaFinite μ] [SigmaFinite ν]
    {f : E → ℂ} {g : F → V} (hf : Integrable f μ) (hg : Integrable g ν) :
    (∫ y, pairFT B μ f y • g y ∂ν) = ∫ x, f x • pairFT B.flip ν g x ∂μ := by
  rw [pairFT_eq_vector, pairFT_eq_vector]
  exact VectorFourier.integral_fourierIntegral_smul_eq_flip Real.continuous_fourierChar
    (continuous_pairForm _) hf hg

lemma ae_eq_of_schwartz_test {f g : E → V} (hf : LocallyIntegrable f μ)
    (hg : LocallyIntegrable g μ)
    (h : ∀ φ : 𝓢(E, ℂ), (∫ x, φ x • f x ∂μ) = ∫ x, φ x • g x ∂μ) : f =ᵐ[μ] g := by
  refine ae_eq_of_integral_contDiff_smul_eq hf hg fun ψ hd hc ↦ ?_
  let φ : 𝓢(E, ℂ) := (hc.comp_left ofReal_zero).toSchwartzMap (ofRealCLM.contDiff.comp hd)
  have he (x) (v : V) : ψ x • v = φ x • v := (coe_smul (ψ x) v).symm
  simp_rw [he]
  exact h φ

omit [MeasurableSpace F] [BorelSpace F] in
lemma ae_eq_of_pairFT_eq [B.IsPerfPair] [SigmaFinite μ] {f g : E → V}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : pairFT B μ f = pairFT B μ g) : f =ᵐ[μ] g := by
  borelize F
  let ν : Measure F := Measure.addHaar
  refine ae_eq_of_schwartz_test hf.locallyIntegrable hg.locallyIntegrable fun φ ↦ ?_
  obtain ⟨φ, rfl⟩ := (pairFTCLM_isHomeomorph B.flip ν).surjective φ
  simp_rw [pairFTCLM_apply]
  rw [integral_pairFT_smul _ φ.integrable hf, integral_pairFT_smul _ φ.integrable hg,
    LinearMap.flip_flip, h]

end

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma integral_inner_pairFT [SigmaFinite μ] [SigmaFinite ν]
    {f : E → H} {g : F → H} (hf : Integrable f μ) (hg : Integrable g ν) :
    (∫ y, ⟪pairFT B μ f y, g y⟫ ∂ν) =
      ∫ x, ⟪f x, pairFT B.flip ν g (-x)⟫ ∂μ := by
  have e (x : E) :
      pairFT B.flip ν g (-x) =
      VectorFourier.fourierIntegral Real.fourierChar ν (-(-B).flip) g x := by
    simp [pairFT, VectorFourier.fourierIntegral]
  simp_rw [e, pairFT_eq_vector]
  exact VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ)
    Real.continuous_fourierChar (continuous_pairForm _) hf hg

variable [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] [B.IsPerfPair]
variable {B}

lemma PairNormalization.parseval {c : ℝ} (h : PairNormalization B μ ν c) (f g : 𝓢(E, H)) :
    (∫ y, ⟪pairFT B μ f y, pairFT B μ g y⟫ ∂ν) = c • ∫ x, ⟪f x, g x⟫ ∂μ := by
  have hi : Integrable (pairFT B μ g) ν := (pairFTCLM B μ g).integrable
  rw [integral_inner_pairFT _ f.integrable hi]
  simp_rw [h.inversion_schwartz g, neg_neg, ← Complex.coe_smul, inner_smul_right]
  exact integral_const_mul _ _

lemma PairNormalization.norm_toLp (h : PairNormalization B μ ν 1) (f : 𝓢(E, H)) :
    ‖(pairFTCLM B μ f).toLp 2 ν‖ = ‖f.toLp 2 μ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    SchwartzMap.inner_toL2_toL2_eq _ _ ν, SchwartzMap.inner_toL2_toL2_eq _ _ μ]
  exact congrArg _ ((h.parseval f f).trans (one_smul _ _))

lemma PairNormalization.exists_L2 (h : PairNormalization B μ ν 1) :
    ∃ U : Lp H 2 μ ≃ₗᵢ[ℂ] Lp H 2 ν,
      ∀ f : 𝓢(E, H), U (f.toLp 2 μ) = (pairFTCLM B μ f).toLp 2 ν := by
  let e := LinearEquiv.ofBijective (pairFTCLM (V := H) B μ).toLinearMap
    (pairFTCLM_isHomeomorph B μ).bijective
  open SchwartzMap in
    refine ⟨e.extendOfIsometry
      (toLpCLM ℂ H 2 μ) (toLpCLM ℂ H 2 ν)
      (denseRange_toLpCLM ENNReal.ofNat_ne_top) (denseRange_toLpCLM ENNReal.ofNat_ne_top)
      h.norm_toLp, fun f ↦ ?_⟩
  exact e.extendOfIsometry_eq _ _ _ _ _ f

/-- L² Fourier transform for dual measures. -/
def PairNormalization.pairL2 (h : PairNormalization B μ ν 1) :
    Lp H 2 μ ≃ₗᵢ[ℂ] Lp H 2 ν := h.exists_L2.choose

lemma PairNormalization.pairL2_toLp (h : PairNormalization B μ ν 1) (f : 𝓢(E, H)) :
    h.pairL2 (f.toLp 2 μ) = (pairFTCLM B μ f).toLp 2 ν :=
  h.exists_L2.choose_spec f

lemma continuous_schwartz_L2_pair (φ : 𝓢(E, ℂ)) :
    Continuous (fun f : Lp H 2 μ ↦ ∫ x, φ x • f x ∂μ) := by
  let B : ℂ →L[ℂ] H →L[ℂ] H := ContinuousLinearMap.lsmul ℂ ℂ
  refine (B.lpPairing μ 2 2 (φ.toLp 2 μ)).continuous.congr fun f ↦ ?_
  rw [B.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [φ.coeFn_toLp 2 μ] with x hx
  rw [hx]
  rfl

lemma PairNormalization.pairL2_weak (h : PairNormalization B μ ν 1) (f : Lp H 2 μ)
    (φ : 𝓢(F, ℂ)) :
    (∫ y, φ y • h.pairL2 f y ∂ν) = ∫ x, pairFT B.flip ν φ x • f x ∂μ := by
  refine congrFun ((SchwartzMap.denseRange_toLpCLM (p := 2) (μ := μ) (F := H)
    ENNReal.ofNat_ne_top).equalizer
    ((continuous_schwartz_L2_pair φ).comp h.pairL2.continuous)
    (continuous_schwartz_L2_pair (pairFTCLM B.flip ν φ)) (funext fun g ↦ ?_)) f
  change (∫ y, φ y • h.pairL2 (g.toLp 2 μ) y ∂ν) =
    ∫ x, pairFT B.flip ν φ x • (g.toLp 2 μ) x ∂μ
  rw [h.pairL2_toLp]
  refine Eq.trans ?_ (((integral_pairFT_smul B.flip (μ := ν) (ν := μ)
    φ.integrable g.integrable).symm).trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [(pairFTCLM B μ g).coeFn_toLp 2 ν] with y hy
    rw [hy]
    rfl
  · refine integral_congr_ae ?_
    filter_upwards [g.coeFn_toLp 2 μ] with x hx
    rw [hx]

lemma PairNormalization.pairL2_ae (h : PairNormalization B μ ν 1) {f : E → H}
    (hf : Integrable f μ) {g : Lp H 2 μ} (hg : ⇑g =ᵐ[μ] f) :
    ⇑(h.pairL2 g) =ᵐ[ν] pairFT B μ f := by
  refine ae_eq_of_schwartz_test ((Lp.memLp _).locallyIntegrable (by norm_num))
    ((continuous_pairFT B hf).locallyIntegrable) fun φ ↦ ?_
  rw [h.pairL2_weak]
  refine Eq.trans ?_ (integral_pairFT_smul B.flip φ.integrable hf)
  exact integral_congr_ae (Filter.Eventually.mono hg fun x hx ↦ by dsimp only; rw [hx])

variable (B) in
lemma exists_pair_dual_measure (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ ν : Measure F, ν.IsAddHaarMeasure ∧ PairNormalization B μ ν 1 := by
  let ν₀ : Measure F := Measure.addHaar
  obtain ⟨c, h⟩ := exists_pairNormalization B μ ν₀
  let b : NNReal := ⟨c⁻¹, inv_nonneg.mpr h.pos.le⟩
  have hb : 0 < b := inv_pos.mpr h.pos
  refine ⟨b • ν₀, ?_, ?_⟩
  · exact Measure.IsAddHaarMeasure.smul ν₀ (c := (b:ENNReal))
      (by exact_mod_cast hb.ne') (by simp)
  · have h' := h.smul zero_lt_one hb
    rwa [one_smul, NNReal.coe_one, one_mul, show (b:ℝ) = c⁻¹ from rfl,
      inv_mul_cancel₀ h.pos.ne'] at h'

end OAI.Analysis.Langlands
