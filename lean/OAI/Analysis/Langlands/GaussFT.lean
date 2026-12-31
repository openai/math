module

public import OAI.Analysis.Langlands.GaussDensity
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Fourier stability of Gaussian-polynomials via completing the square
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory
open scoped Real

namespace OAI.Analysis.Langlands

open scoped SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {q : E → ℝ}


lemma IsPosQuad.exists_duality (hq : IsPosQuad q) :
    ∃ A : E ≃ₗ[ℝ] Module.Dual ℝ E,
      (∀ x, A x x = q x) ∧ (∀ x y, A x y = A y x) := by
  obtain ⟨Q, hQ, rfl⟩ := hq
  let B : E →ₗ[ℝ] Module.Dual ℝ E := QuadraticMap.associated Q
  have he x : B x x = Q x := QuadraticMap.associated_eq_self_apply ℝ Q x
  have hi : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx'
    have := hQ x hx'
    rw [← he, hx] at this
    exact (lt_irrefl (0 : ℝ)) this
  have hs := (B.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hi
  exact ⟨LinearEquiv.ofBijective B ⟨hi, hs⟩, he, QuadraticMap.associated_isSymm ℝ Q⟩

section
variable [AddCommGroup F] [Module ℝ F]

/-- Condition that `q'` on `F` is dual to `q` on `E` with respect to `B`.
Does not presume perfect pairing (nor positivity of `q'`). -/
def IsDualQuad (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (q : E → ℝ) (q' : F → ℝ) : Prop :=
  ∀ y, ∃ v, q' y = q v ∧ ∀ x, 2 * B x y = q (x+v) - q x - q v

omit [FiniteDimensional ℝ E] in
lemma IsDualQuad.eq {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {q' : F → ℝ}
    (h : IsDualQuad B q q') (A : E ≃ₗ[ℝ] Module.Dual ℝ E)
    (he : ∀ x, A x x = q x) (hs : ∀ x y, A x y = A y x) (y : F) :
    q' y = q (A.symm (B.flip y)) := by
  obtain ⟨v, hv, hv'⟩ := h y
  suffices B.flip y = A v by rw [this, A.symm_apply_apply]; exact hv
  ext x
  change B x y = _
  specialize hv' x
  simp only [← he, map_add, LinearMap.add_apply, hs x v] at hv'
  linarith

end

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

private def NiceShift (f : ℝ → E → E → ℂ) : Prop :=
  ∀ p, IsRealPoly p →
  (∀ t v, Integrable (fun x ↦ p x * f t v x) μ) ∧
  ∃ R : ℂ → E → ℂ, (∀ v, Differentiable ℂ (fun z ↦ R z v)) ∧
    (∀ z, IsRealPoly (R z)) ∧ ∀ (t : ℝ) v, R t v = ∫ x, p x * f t v x ∂μ

section
variable {μ}
omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

private lemma NiceShift.mul_left {f} (hf : NiceShift μ f) {p} (hp : IsRealPoly p) :
    NiceShift μ (fun t v x ↦ p x * f t v x) := by
  intro r hr
  simp_rw [← mul_assoc]
  exact hf _ (hr.mul hp)

private lemma NiceShift.add {f g} (hf : NiceShift μ f) (hg : NiceShift μ g) :
    NiceShift μ (fun t v x ↦ f t v x + g t v x) := by
  intro p hp
  obtain ⟨hi, R, dR, pR, eR⟩ := hf p hp
  obtain ⟨hj, S, dS, pS, eS⟩ := hg p hp
  simp_rw [mul_add]
  exact ⟨fun t v ↦ (hi t v).add (hj t v),
    fun z v ↦ R z v + S z v, fun v ↦ (dR v).add (dS v), fun z ↦ (pR z).add (pS z),
    fun t v ↦ by dsimp only; rw [eR, eS, integral_add (hi t v) (hj t v)]⟩

private lemma NiceShift.mul_dir {f} (hf : NiceShift μ f) {p} (hp : IsRealPoly p) :
    NiceShift μ (fun t v x ↦ ((t:ℂ)*p v) * f t v x) := by
  intro r hr
  obtain ⟨hi, R, dR, pR, eR⟩ := hf r hr
  simp_rw [mul_left_comm (r _) (_ * p _)]
  exact ⟨fun t v ↦ (hi t v).const_mul _,
    fun z v ↦ z * p v * R z v, fun v ↦ (differentiable_id.mul_const _).mul (dR v),
    fun z ↦ ((IsRealPoly.const z).mul hp).mul (pR z),
    fun t v ↦ by dsimp only; rw [eR, integral_const_mul]⟩

private lemma NiceShift.mul_shift {f} (hf : NiceShift μ f) {p} (hp : IsRealPoly p) :
    NiceShift μ (fun t v x ↦ p (x + t • v) * f t v x) := by
  induction hp using IsRealPoly.induction generalizing f with
  | const c => exact hf.mul_left (.const c)
  | linear L =>
    simp_rw [map_add, add_mul, map_smul, real_smul]
    exact (hf.mul_left (.linear L)).add (hf.mul_dir (.linear L))
  | add _ _ _ _ ih jh => simp_rw [add_mul]; exact (ih hf).add (jh hf)
  | mul _ _ _ _ ih jh => simp_rw [mul_assoc]; exact ih (jh hf)

end

lemma exists_poly_shift (f : 𝓢(E, ℂ)) {p} (hp : IsRealPoly p) :
    ∃ R : ℂ → E → ℂ, (∀ v, Differentiable ℂ (fun z ↦ R z v)) ∧
      (∀ z, IsRealPoly (R z)) ∧
      ∀ (t : ℝ) v, R t v = ∫ x, p (x + t • v) * f x ∂μ := by
  have hf : NiceShift μ (fun _ _ ↦ f) := by
    intro g hg
    have hi := (SchwartzMap.smulLeftCLM ℂ g f).integrable (μ := μ)
    rw [SchwartzMap.smulLeftCLM_apply hg.hasTemperateGrowth] at hi
    exact ⟨fun _ _ ↦ hi, fun _ _ ↦ ∫ x, g x * f x ∂μ,
      fun _ ↦ differentiable_const _, fun _ ↦ .const _, fun _ _ ↦ rfl⟩
  simpa only [one_mul] using (hf.mul_shift hp _ (.const 1)).2

lemma differentiable_gauss_exp (hq : IsPosQuad q) (L : E →L[ℝ] ℂ) {p} (hp : IsRealPoly p) :
    Differentiable ℂ (fun z ↦ ∫ x, exp (z * L x) * (p x * hq.gauss x) ∂μ) := by
  obtain ⟨f, hf, he⟩ := exists_gauss_generating hq L
  let T := (SchwartzMap.integralCLM ℂ μ).comp (SchwartzMap.smulLeftCLM ℂ p)
  have ht z : T (f z) = ∫ x, exp (z * L x) * (p x * hq.gauss x) ∂μ := by
    change (∫ x, SchwartzMap.smulLeftCLM ℂ p (f z) x ∂μ) = _
    simp_rw [SchwartzMap.smulLeftCLM_apply hp.hasTemperateGrowth,
      he, smul_eq_mul, mul_left_comm (p _)]
  simp_rw [← ht]
  intro z
  refine (hasDerivAt_complex_schwartz_clm (f := f)
    (g := fun w ↦ SchwartzMap.smulLeftCLM ℂ (⇑L) (f w)) ?_
    ((SchwartzMap.smulLeftCLM ℂ (⇑L)).continuous.comp hf) T z).differentiableAt
  intro x w
  simp only [SchwartzMap.smulLeftCLM_apply L.hasTemperateGrowth, he, smul_eq_mul]
  convert! ((hasDerivAt_id' w).mul_const (L x)).cexp.mul_const (hq.gauss x) using 1
  ring

open Topology Filter

lemma fourier_gauss_poly (hq : IsPosQuad q)
    (A : E ≃ₗ[ℝ] Module.Dual ℝ E)
    (he : ∀ x, A x x = q x) (hs : ∀ x y, A x y = A y x)
    {p} (hp : IsRealPoly p) (v : E)
    {R : ℂ → ℂ} (hR : Differentiable ℂ R)
    (er : ∀ t : ℝ, R t = ∫ x, p (x + t • v) * hq.gauss x ∂μ) :
    (∫ x, Real.fourierChar (A v x) • (p x * hq.gauss x) ∂μ) =
      R I * hq.gauss v := by
  let L := ofRealCLM.comp ((2 * π) • (A v).toContinuousLinearMap)
  let S (z : ℂ) := R z * exp (π * z ^ 2 * q v)
  have hS : Differentiable ℂ S := by unfold S; fun_prop
  let U (z : ℂ) := ∫ x, exp (z * L x) * (p x * hq.gauss x) ∂μ
  have hU : Differentiable ℂ U := differentiable_gauss_exp μ hq L hp
  have hL x : L x = ((2 * π * A v x : ℝ) : ℂ) := rfl
  have eu (t : ℝ) : U t = S t := by
    unfold U S
    rw [← integral_add_right_eq_self _ (t • v), er, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [mul_left_comm, mul_assoc, IsPosQuad.gauss_apply, IsPosQuad.gauss_apply,
      ofReal_exp, ofReal_exp, ← exp_add, ← exp_add]
    congr 2
    simp only [hL, ← he, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      hs x v, smul_eq_mul]
    push_cast; ring
  have eq : U = S := by
    apply AnalyticOnNhd.eq_of_frequently_eq (z₀ := ((0 : ℝ) : ℂ))
      (fun z _ ↦ hU.analyticAt z) (fun z _ ↦ hS.analyticAt z)
    have ht : Tendsto Complex.ofReal (𝓝[≠] 0) (𝓝[≠] ((0 : ℝ) : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds,
        (eventually_mem_nhdsWithin).mono (fun _ hx e ↦ hx (ofReal_injective e))⟩
    intro h
    obtain ⟨t, ht⟩ := (ht.eventually h).exists
    exact ht (eu t)
  refine Eq.trans ?_ ((congrFun eq I).trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change (Real.fourierChar (A v x) : ℂ) * _ = exp (I * L x) * _
    rw [Real.fourierChar_apply, hL, mul_comm I]
  · simp [S]

variable [NormedAddCommGroup F] [NormedSpace ℝ F]
  {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {q' : F → ℝ}

lemma pairFT_gauss (hq : IsPosQuad q) (hd : IsDualQuad B q q') (y : F) :
    pairFT B μ hq.gauss y =
      (∫ x, hq.gauss x ∂μ) * (Real.exp (-π * q' y) : ℂ) := by
  obtain ⟨A, he, hs⟩ := hq.exists_duality
  rw [hd.eq A he hs y]
  have h := fourier_gauss_poly μ hq A he hs (.const 1) (A.symm (B.flip y))
    (differentiable_const (∫ x, hq.gauss x ∂μ)) (fun _ ↦ by simp)
  simp only [LinearEquiv.apply_symm_apply, one_mul] at h
  rw [← hq.gauss_apply]
  exact h

lemma pairFT_mem_gauss [FiniteDimensional ℝ F] [B.IsPerfPair]
    (hq : IsPosQuad q) (hd : IsDualQuad B q q')
    {f} (hf : f ∈ gaussSubmodule q) : pairFTCLM B μ f ∈ gaussSubmodule q' := by
  obtain ⟨A, he, hs⟩ := hq.exists_duality
  obtain ⟨p, hp, hf⟩ := hf
  obtain ⟨R, dR, pR, eR⟩ := exists_poly_shift μ hq.gauss hp
  refine ⟨_, (pR I).comp (A.symm.toLinearMap.comp B.flip), fun y ↦ ?_⟩
  rw [hd.eq A he hs y, ← hq.gauss_apply, pairFTCLM_apply, pairFT]
  let v := A.symm (B.flip y)
  refine Eq.trans ?_ (fourier_gauss_poly μ hq A he hs hp v (dR v) (fun t ↦ eR t v))
  simp [v, hf]

open scoped ComplexOrder in
lemma integral_gauss_normalized {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} [B.IsPerfPair]
    (hq : IsPosQuad q) (hd : IsDualQuad B q q) (hn : PairNormalization B μ μ 1) :
    (∫ x, hq.gauss x ∂μ) = 1 := by
  let c := ∫ x, hq.gauss x ∂μ
  have hc : 0 ≤ c := integral_nonneg fun x ↦ by rw [IsPosQuad.gauss_apply]; positivity
  have e y : pairFT B μ hq.gauss y = c * hq.gauss y := by
    rw [pairFT_gauss μ hq hd, ← hq.gauss_apply]
  have h0 : q 0 = 0 := by obtain ⟨A, he, -⟩ := hq.exists_duality; simp [← he]
  have hg : hq.gauss 0 = 1 := by simp [h0]
  have h := hn.inversion_schwartz hq.gauss 0
  rw [pairFT, neg_zero, one_smul, hg] at h
  simp only [e, map_zero, AddChar.map_zero_eq_one, one_smul, integral_const_mul] at h
  change c * c = 1 at h
  rcases sq_eq_one_iff.mp ((sq _).trans h) with h | h
  · exact h
  · rw [h] at hc
    norm_num at hc

end OAI.Analysis.Langlands
