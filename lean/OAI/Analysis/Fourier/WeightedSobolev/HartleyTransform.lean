module

public import OAI.Analysis.Fourier.WeightedSobolev.FourierCoefficients
public import OAI.Analysis.VectorCalculus.Basic
public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Hartley transform

First work with values in a complex Hilbert space. We build the transform as
`((1+i)/2) F + ((1-i)/2) F⁻¹` for the usual complex Fourier transform `F`.
This agrees with the integral on L¹∩L², is self-adjoint and squares to one.

Transport to general finite-dimensional real spaces by presenting as
linear retracts of complex Hilbert spaces. The integral formula ensures
naturality for all postcompositions by real linear maps, hence no dependence
on the retraction.
-/

open OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Fourier

@[expose] public noncomputable section
open _root_.MeasureTheory Filter
open scoped Real RealInnerProductSpace Topology

namespace WeightedSobolev.HartleySpace

open scoped FastNormed FastVector FastLp FastSob

/-! ## Preliminaries on L² -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem L2_induction [NormedSpace ℝ E] {p : SpatialL2 E → Prop} (f : SpatialL2 E)
    (hc : IsClosed {g | p g}) (h : ∀ g : SpatialL2 E, Integrable g → p g) : p f := by
  refine closure_minimal ?_ hc (Lp.dense_hasCompactSupport_contDiff (by simp) f)
  rintro g ⟨_, he, hk, hg⟩
  exact h g ((hg.continuous.integrable_of_hasCompactSupport hk).congr he.symm)

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- Reflection, f ↦ f (-·). -/
def reflectL2 : SpatialL2 E →ₗᵢ[ℝ] SpatialL2 E :=
  Lp.compMeasurePreservingₗᵢ ℝ _ mpNeg

theorem reflectL2_ae (f : SpatialL2 E) :
    (reflectL2 f : R3 → E) =ᵐ[volume] fun x => f (-x) :=
  Lp.coeFn_compMeasurePreserving f mpNeg

theorem reflectL2_reflectL2 (f : SpatialL2 E) : reflectL2 (reflectL2 f) = f := by
  refine Lp.ext ((reflectL2_ae _).trans ?_)
  filter_upwards [aeNeg (reflectL2_ae f)] with x hx
  simpa using hx

/-- Pointwise action of a continuous linear map. -/
def mapL2 (L : E →L[ℝ] F) : SpatialL2 E →L[ℝ] SpatialL2 F :=
  L.compLpL 2 volume

theorem mapL2_ae (L : E →L[ℝ] F) (f : SpatialL2 E) :
    (mapL2 L f : R3 → F) =ᵐ[volume] fun x => L (f x) :=
  L.coeFn_compLpL _

theorem integrable_mapL2 (L : E →L[ℝ] F) {f : SpatialL2 E} (hf : Integrable f) :
    Integrable (mapL2 L f) :=
  (L.integrable_comp hf).congr (mapL2_ae _ _).symm

theorem injective_mapL2 (L : E →L[ℝ] F) (hL : Function.Injective L) :
    Function.Injective (mapL2 L) := by
  intro f g he
  apply Lp.ext
  filter_upwards [mapL2_ae L f, mapL2_ae L g] with x hf hg
  exact hL (by rw [← hf, he, hg])

theorem norm_mapL2 (L : E →L[ℝ] F) (hL : ∀ x, ‖L x‖ = ‖x‖) (f : SpatialL2 E) :
    ‖mapL2 L f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
    (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_)
  filter_upwards [mapL2_ae L f] with x hx
  rw [hx, hL]

/-! ## Hartley kernel -/

theorem cas_le (ξ x : R3) : ‖cas ξ x‖ ≤ 2 :=
  (norm_add_le _ _).trans
    ((add_le_add (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)).trans (by norm_num))

theorem continuous_cas (ξ : R3) : Continuous (cas ξ) := by unfold cas; fun_prop

theorem cas_comm (ξ x : R3) : cas ξ x = cas x ξ := by
  unfold cas
  rw [real_inner_comm]

theorem cas_neg (ξ x : R3) : cas (-ξ) x = cas ξ (-x) := by
  unfold cas
  rw [inner_neg_left, inner_neg_right]

theorem cas_smul_le (f : R3 → E) (ξ : R3) :
    ∀ᵐ x ∂volume, ‖cas ξ x • f x‖ ≤ 2 * ‖f x‖ := by
  refine Eventually.of_forall fun x => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (cas_le ..) (norm_nonneg _)

theorem integrable_cas {f : R3 → E} (hf : Integrable f) (ξ : R3) :
    Integrable (fun x => cas ξ x • f x) :=
  hf.bdd_smul 2 (continuous_cas ξ).aestronglyMeasurable (Eventually.of_forall (cas_le ξ))

theorem continuous_hartleyIntegral {f : R3 → E} (hf : Integrable f) :
    Continuous (hartleyIntegral f) := by
  refine continuous_of_dominated (fun ξ => (integrable_cas hf ξ).1)
    (cas_smul_le f) (hf.norm.const_mul _) (Eventually.of_forall fun x => ?_)
  simp only [cas_comm _ x]
  exact (continuous_cas x).smul continuous_const

theorem norm_hartleyIntegral {f : R3 → E} (hf : Integrable f) (ξ : R3) :
    ‖hartleyIntegral f ξ‖ ≤ 2 * ∫ x, ‖f x‖ := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hf.norm.const_mul _) (cas_smul_le _ _)

theorem hartleyIntegral_congr {f g : R3 → E} (h : f =ᵐ[volume] g) :
    hartleyIntegral f = hartleyIntegral g :=
  funext fun _ => integral_congr_ae (h.mono fun x hx => congrArg (cas _ x • ·) hx)

theorem hartleyIntegral_map [CompleteSpace E] [CompleteSpace F] (L : E →L[ℝ] F)
    {f : R3 → E} (hf : Integrable f) (ξ : R3) :
    hartleyIntegral (fun x => L (f x)) ξ = L (hartleyIntegral f ξ) := by
  unfold hartleyIntegral
  rw [← L.integral_comp_comm (integrable_cas hf ξ)]
  simp only [map_smul]

theorem hartleyIntegral_mapL2 [CompleteSpace E] [CompleteSpace F] (L : E →L[ℝ] F)
    {f : SpatialL2 E} (hf : Integrable f) (ξ : R3) :
    hartleyIntegral (mapL2 L f) ξ = L (hartleyIntegral f ξ) := by
  rw [hartleyIntegral_congr (mapL2_ae ..)]
  exact hartleyIntegral_map L hf ξ

end

open FourierTransform

/-! ## Complex Hilbert spaces -/

namespace ComplexTheory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open scoped SchwartzMap ContDiff

/-- Fourier on L² agrees with the integral on L¹∩L²; test against
Schwartz functions and use compatibility on tempered distributions. -/
theorem fourier_ae {f : SpatialL2 E} (hf : Integrable f) :
    ((𝓕 f : SpatialL2 E) : R3 → E) =ᵐ[volume] 𝓕 (f : R3 → E) := by
  have key (g : 𝓢(R3, ℂ)) :
      ∫ x, g x • 𝓕 f x = ∫ x, g x • 𝓕 (f : R3 → E) x := by
    rw [← Lp.toTemperedDistribution_apply, ← Lp.fourier_toTemperedDistribution_eq,
      TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ R3) (μ := volume)
      Real.continuous_fourierChar continuous_inner g.integrable hf
    rw [flip_innerₗ] at this
    exact this
  have hc : Continuous (𝓕 (f : R3 → E)) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ R3)
      Real.continuous_fourierChar continuous_inner hf
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 f)).locallyIntegrable (by norm_num)) hc.locallyIntegrable ?_
  intro g hg hk
  let g' : 𝓢(R3, ℂ) :=
    (show HasCompactSupport (Complex.ofRealCLM ∘ g) from hk.comp_left rfl).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg)
  simp_rw [← Complex.coe_smul]
  exact key g'

theorem fourierInv_reflect (f : SpatialL2 E) :
    𝓕⁻ f = reflectL2 (𝓕 f) := by
  refine DenseRange.induction_on (p := fun f => 𝓕⁻ f = reflectL2 (𝓕 f))
    (SchwartzMap.denseRange_toLpCLM (by simp)) f
    (isClosed_eq continuous_fourierInv (reflectL2.continuous.comp continuous_fourier)) ?_
  intro g
  rw [SchwartzMap.toLpCLM_apply, SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourier_eq]
  refine Lp.ext (EventuallyEq.trans ?_ (reflectL2_ae _).symm)
  filter_upwards [(𝓕⁻ g).coeFn_toLp 2 volume, aeNeg ((𝓕 g).coeFn_toLp 2 volume)]
    with x hx hy
  rw [hx, hy, SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe,
    Real.fourierInv_eq_fourier_neg]

theorem fourier_square (f : SpatialL2 E) : 𝓕 (𝓕 f) = reflectL2 f := by
  rw [← reflectL2_reflectL2 (𝓕 (𝓕 f)), ← fourierInv_reflect, fourierInv_fourier_eq]

theorem fourierInv_square (f : SpatialL2 E) : 𝓕⁻ (𝓕⁻ f) = reflectL2 f := by
  rw [fourierInv_reflect, fourier_fourierInv_eq]

-- Mixing with matrix [[a,b],[b,a]] is a square root of swapping.
def a : ℂ := (1 + Complex.I) / 2
def b : ℂ := (1 - Complex.I) / 2

theorem mix_mix {X : Type} [AddCommGroup X] [Module ℂ X] (x y : X) :
    a • (a • x + b • y) + b • (a • y + b • x) = y := by
  have h : a * a + b * b = 0 := by
    unfold a b
    linear_combination Complex.I_sq / 2
  have h' : a * b + b * a = 1 := by
    unfold a b
    linear_combination -Complex.I_sq / 2
  rw [smul_add, smul_add, add_comm (b • (a • y)), add_add_add_comm]
  simp only [smul_smul, ← add_smul, h, h', zero_smul, one_smul, zero_add]

/-- Hartley as the stated combination of Fourier and inverse Fourier.

Its square is the identity: Fourier and inverse Fourier have the same
square (reflection), and the rest is `mix_mix` algebra. It is
self-adjoint since `a` and `b` are conjugate. -/
def H : SpatialL2 E →L[ℂ] SpatialL2 E :=
  a • fourierCLM ℂ _ + b • fourierInvCLM ℂ _

theorem H_apply (f : SpatialL2 E) : H f = a • 𝓕 f + b • 𝓕⁻ f := rfl

theorem H_square (f : SpatialL2 E) : H (H f) = f := by
  simp only [H_apply, FourierTransform.fourier_add, fourierInv_add, fourier_smul, fourierInv_smul,
    fourier_fourierInv_eq, fourierInv_fourier_eq, fourier_square, fourierInv_square, mix_mix]

theorem H_symm (x y : SpatialL2 E) : inner ℂ (H x) y = inner ℂ x (H y) := by
  have ha : (starRingEnd ℂ) a = b := by simp [map_ofNat, a, b, sub_eq_add_neg]
  have hb : (starRingEnd ℂ) b = a := by simp [map_ofNat, a, b]
  rw [H_apply, H_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, ha, hb, ← Lp.inner_fourier_eq (𝓕⁻ x),
    ← Lp.inner_fourier_eq x (𝓕⁻ y), fourier_fourierInv_eq, fourier_fourierInv_eq, add_comm]

theorem norm_H (f : SpatialL2 E) : ‖H f‖ = ‖f‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), H_symm, H_square, ← norm_eq_sqrt_re_inner]

theorem kernel (ξ x : R3) :
    a * (𝐞 (-⟪x, ξ⟫) : ℂ) + b * (𝐞 (-⟪x, -ξ⟫) : ℂ) = cas ξ x := by
  rw [cas_comm ξ x, inner_neg_right, neg_neg, Real.fourierChar_apply,
    Real.fourierChar_apply, Complex.exp_mul_I, Complex.exp_mul_I, mul_neg, Complex.ofReal_neg,
    Complex.cos_neg, Complex.sin_neg, cas, Complex.ofReal_add,
    Complex.ofReal_cos, Complex.ofReal_sin]
  unfold a b
  linear_combination -Complex.sin ((2 * π * ⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I_sq

omit [CompleteSpace E] in
theorem mixed_integral {f : R3 → E} (hf : Integrable f) (ξ : R3) :
    a • 𝓕 f ξ + b • 𝓕 f (-ξ) = hartleyIntegral f ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_smul, ← integral_smul, ← integral_add]
  · refine integral_congr_ae (Eventually.of_forall ?_)
    intro x
    dsimp only
    rw [Circle.smul_def, Circle.smul_def, smul_smul, smul_smul, ← add_smul, kernel,
      Complex.coe_smul]
  · exact ((Real.fourierIntegral_convergent_iff ξ).mpr hf).smul a
  · exact ((Real.fourierIntegral_convergent_iff (-ξ)).mpr hf).smul b

theorem H_mix_ae (f : SpatialL2 E) :
    (H f : R3 → E) =ᵐ[volume] fun ξ => a • 𝓕 f ξ + b • 𝓕 f (-ξ) := by
  rw [H_apply, fourierInv_reflect]
  exact (Lp.coeFn_add _ _).trans ((Lp.coeFn_smul _ _).add
    ((Lp.coeFn_smul _ _).trans ((reflectL2_ae _).const_smul _)))

theorem H_kernel : HasKernel ((H (E := E)).restrictScalars ℝ) := by
  intro f hf
  refine (H_mix_ae f).trans ?_
  filter_upwards [fourier_ae hf, aeNeg (fourier_ae hf)] with ξ h h'
  rw [h, h', mixed_integral hf]

end ComplexTheory

/-! ## Finite dimensional real targets -/

section Kernel
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [CompleteSpace E] [CompleteSpace F]

theorem HasKernel.retract {T : SpatialL2 F →L[ℝ] SpatialL2 F} (hT : HasKernel T)
    (i : E →L[ℝ] F) (p : F →L[ℝ] E) (h : Function.LeftInverse p i) :
    HasKernel (mapL2 p ∘L T ∘L mapL2 i) := by
  intro f hf
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  refine (mapL2_ae _ _).trans ?_
  filter_upwards [hT _ (integrable_mapL2 i hf)] with ξ hξ
  rw [hξ, hartleyIntegral_mapL2 i hf]
  exact h _

theorem HasKernel.natural {T : SpatialL2 E →L[ℝ] SpatialL2 E} (hT : HasKernel T)
    {S : SpatialL2 F →L[ℝ] SpatialL2 F} (hS : HasKernel S)
    (i : E →L[ℝ] F) (f : SpatialL2 E) :
    mapL2 i (T f) = S (mapL2 i f) := by
  induction f using L2_induction with
  | hc =>
    exact isClosed_eq ((mapL2 i).continuous.comp T.continuous)
      (S.continuous.comp (mapL2 i).continuous)
  | h f hf =>
    refine Lp.ext ((mapL2_ae _ _).trans ?_)
    filter_upwards [hT f hf, hS _ (integrable_mapL2 i hf)] with ξ ht hs
    rw [ht, hs, hartleyIntegral_mapL2 i hf]

end Kernel

section Real

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem retraction :
    ∃ (d : ℕ) (i : E →L[ℝ] V d ℂ) (p : V d ℂ →L[ℝ] E), Function.LeftInverse p i := by
  let d := Module.finrank ℝ E
  let e : E ≃L[ℝ] V d := toEuclidean
  exact ⟨d, ofRealVec ℂ ∘L e, e.symm.toContinuousLinearMap ∘L reVec ℂ, fun x => by simp⟩

/-- The totalized operator realizes the kernel. -/
theorem hartley_kernel : HasKernel (hartley (E := E)) := by
  obtain ⟨d, i, p, h⟩ := retraction (E := E)
  exact realizing_spec (p := HasKernel) ⟨_, ComplexTheory.H_kernel.retract i p h⟩

theorem hartley_mapL2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (i : E →L[ℝ] F) (f : SpatialL2 E) :
    hartley (mapL2 i f) = mapL2 i (hartley f) :=
  (hartley_kernel.natural hartley_kernel i f).symm

theorem hartley_ae {g : SpatialL2 E} (hg : Integrable g) :
    (hartley g : R3 → E) =ᵐ[volume] hartleyIntegral g :=
  hartley_kernel _ hg

theorem hartley_map {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (L : E →L[ℝ] F) {f : SpatialL2 E} {g : SpatialL2 F}
    (h : (g : R3 → F) =ᵐ[volume] fun x => L (f x)) :
    (hartley g : R3 → F) =ᵐ[volume] fun x => L (hartley f x) := by
  have hg : g = mapL2 L f := Lp.ext (h.trans (mapL2_ae L f).symm)
  rw [hg, hartley_mapL2]
  exact mapL2_ae _ _

open ComplexTheory

/-- How the transform compares to Fourier on mapping the target into
any complex Hilbert space. -/
theorem complex_target {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (i : E →L[ℝ] F) (f : SpatialL2 E) :
    mapL2 i (hartley f) = H (mapL2 i f) :=
  hartley_kernel.natural H_kernel i f

@[simp] theorem hartley_hartley (f : SpatialL2 E) : hartley (hartley f) = f := by
  obtain ⟨d, i, _, h⟩ := retraction (E := E)
  apply injective_mapL2 i h.injective
  rw [complex_target, complex_target, H_square]

end Real

@[simp] theorem norm_hartley {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : SpatialL2 E) : ‖hartley f‖ = ‖f‖ := by
  let i := (ofRealVec ℂ).comp
    (stdOrthonormalBasis ℝ E).repr.toContinuousLinearEquiv.toContinuousLinearMap
  have hi (x : E) : ‖i x‖ = ‖x‖ := by simp [i]
  rw [← norm_mapL2 i hi f, ← norm_mapL2 i hi (hartley f), complex_target, ComplexTheory.norm_H]

/-! ## Comparison to Fourier norms

Mixing the values at ξ and -ξ by the complex constants a,b is an isometry,
and commutes with a radial weight. Thus Hartley and Fourier give exactly
the same (extended) weighted L² norm. This also holds on embedding a real
target isometrically into a complex one.
-/

open ComplexTheory

section Mix
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

-- The mixing preserves norm because it's H ∘ inverse Fourier.
private theorem mix_le {f g : R3 → E} (_hf : AEStronglyMeasurable f volume)
    (h : g =ᵐ[volume] fun x => a • f x + b • f (-x)) :
    eLpNorm g 2 volume ≤ eLpNorm f 2 volume := by
  rcases eq_or_ne (eLpNorm f 2 volume) ⊤ with e | e
  · rw [e]; exact le_top
  let u := (show MemLp f 2 volume from e.lt_top).toLp f
  have hu : (u : R3 → E) =ᵐ[volume] f := MemLp.coeFn_toLp _
  have hH : (H (𝓕⁻ u) : R3 → E) =ᵐ[volume] g := by
    filter_upwards [h, H_mix_ae (𝓕⁻ u), hu, aeNeg hu] with x h hH e e'
    rw [hH, fourier_fourierInv_eq, e, e', h]
  have hi : ‖𝓕⁻ u‖ = ‖u‖ := (Lp.fourierTransformₗᵢ R3 E).symm.norm_map _
  apply le_of_eq
  rw [← eLpNorm_congr_ae hH, ← eLpNorm_congr_ae hu, ← Lp.enorm_def, ← Lp.enorm_def,
    ← ofReal_norm, ← ofReal_norm, norm_H, hi]

private theorem mix_eq {f g : R3 → E} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume)
    (h : g =ᵐ[volume] fun x => a • f x + b • f (-x)) :
    eLpNorm g 2 volume = eLpNorm f 2 volume := by
  refine le_antisymm (mix_le hf h) ?_
  rw [← eLpNorm_comp_measurePreserving hf mpNeg]
  refine mix_le hg ?_
  filter_upwards [h, aeNeg h] with x e e'
  rw [e, e', neg_neg, mix_mix]
  rfl

end Mix

/-- The exact comparison to ordinary Fourier norms. -/
theorem weighted_fourier {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (i : E →L[ℝ] F) (hi : ∀ x, ‖i x‖ = ‖x‖)
    (w : Weight) (f : SpatialL2 E) :
    eLpNorm (fun ξ => w ξ • hartley f ξ) 2 volume =
      eLpNorm (fun ξ => w ξ • 𝓕 (mapL2 i f) ξ) 2 volume := by
  have he : (H (mapL2 i f) : R3 → F) =ᵐ[volume] fun ξ => i (hartley f ξ) := by
    rw [← complex_target]
    exact mapL2_ae _ _
  have hm (u : SpatialL2 F) : AEStronglyMeasurable (fun ξ => w ξ • u ξ) volume :=
    w.continuous.aestronglyMeasurable.smul (Lp.memLp u).aestronglyMeasurable
  trans eLpNorm (fun ξ => w ξ • H (mapL2 i f) ξ) 2 volume
  · apply eLpNorm_congr_norm_ae
      (w.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)) (hm _)
    filter_upwards [he] with ξ he
    rw [he, ← map_smul, hi]
    rfl
  · refine mix_eq (hm _) (hm _) ?_
    filter_upwards [H_mix_ae (mapL2 i f)] with ξ h
    have aux (x y : F) :
        w ξ • (a • x + b • y) = a • (w ξ • x) + b • (w (-ξ) • y) := by
      rw [w.neg, smul_add, smul_comm (w ξ) a, smul_comm (w ξ) b]
    exact (congrArg (w ξ • ·) h).trans (aux _ _)

end WeightedSobolev.HartleySpace

end

end OAI.Analysis.Fourier
