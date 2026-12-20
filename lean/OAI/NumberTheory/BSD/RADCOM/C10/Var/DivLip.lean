module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.DivBasic
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Passing to weak divergence from a.e. divergence in locally Lipschitz case
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.DivBound
open Set Topology Filter MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω s : Set E} {F G : E → E} {c d φ : E → ℝ}

variable [FiniteDimensional ℝ E]


section
variable [MeasurableSpace E] [BorelSpace E]

private lemma Test.line (h : Test Ω φ) {f : E → ℝ} {K : NNReal} (hf : LipschitzWith K f) (v : E)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    let g := fun x => fderiv ℝ φ x v * f x + φ x * lineDeriv ℝ f x v
    Integrable g μ ∧ ∫ x, g x ∂μ = 0 := by
  have hi : Integrable (fun x => φ x * lineDeriv ℝ f x v) μ :=
    (hf.locallyIntegrable_lineDeriv v).integrable_smul_left_of_hasCompactSupport
      h.smooth.continuous h.compact
  have hj : Integrable (fun x => fderiv ℝ φ x v * f x) μ := by
    refine Continuous.integrable_of_hasCompactSupport
      (((h.smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hf.continuous)
      (.of_support_subset_isCompact h.compact ?_)
    intro x hx
    by_contra h
    exact hx (by simp [fderiv_of_notMem_tsupport ℝ h])
  refine ⟨hj.add hi, ?_⟩
  obtain ⟨_, hl⟩ := h.smooth.lipschitzWith_of_hasCompactSupport h.compact one_ne_zero
  rw [integral_add hj hi]
  conv => lhs; rhs; arg 2; ext x; rw [mul_comm]
  rw [hf.integral_lineDeriv_mul_eq hl h.compact v]
  simp_rw [show ∀ x, lineDeriv ℝ φ x (-v) = -fderiv ℝ φ x v from
    fun x => ((h.smooth.differentiable one_ne_zero x).lineDeriv_eq_fderiv).trans (map_neg _ _),
    neg_mul, integral_neg]
  exact add_neg_cancel _
end

lemma of_ae (hF : LocallyLipschitzOn Ω F) (hc : ContinuousOn c Ω)
    (h : ∀ [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure],
      ∀ᵐ x ∂μ, x ∈ interior Ω → LinearMap.trace ℝ E (fderiv ℝ F x).toLinearMap ≤ c x) :
    DivBound Ω F c := by
  refine ⟨hF.continuousOn, hc, ?_⟩
  intro φ hφ _ _ μ _
  -- Extend from compact neighborhood to a globally Lipschitz field
  obtain ⟨K, hK, hsub, hKΩ⟩ := exists_compact_between hφ.compact isOpen_interior hφ.loc
  obtain ⟨_, hl⟩ := (hF.mono (hKΩ.trans interior_subset)).exists_lipschitzOnWith_of_compact hK
  obtain ⟨G, hG, he⟩ := hl.extend_finite_dimension
  let b := Module.finBasis ℝ E
  let p i := (b.coord i).toContinuousLinearMap
  let g i x := fderiv ℝ φ x (b i) * p i (G x) + φ x * lineDeriv ℝ (p i ∘ G) x (b i)
  have hg i : Integrable (g i) μ ∧ ∫ x, g i x ∂μ = 0 :=
    hφ.line ((p i).lipschitzWith.comp hG) (b i) μ
  have heq : ∫ x, ∑ i, g i x ∂μ = 0 := by
    rw [integral_finsetSum _ (fun i _ => (hg i).1)]
    exact Finset.sum_eq_zero (fun i _ => (hg i).2)
  rw [← heq]
  refine integral_mono_ae (integrable_finsetSum _ fun i _ => (hg i).1)
    (hφ.integrable hF.continuousOn hc) ?_
  filter_upwards [hG.ae_differentiableAt, h μ] with x hd ht
  change ∑ i, g i x ≤ pairing φ F c x
  by_cases hx : x ∈ tsupport φ
  · have hx' : F =ᶠ[𝓝 x] G := Eventually.mono (mem_interior_iff_mem_nhds.mp (hsub hx))
      (fun _ hy => he hy)
    specialize ht (hφ.loc hx)
    rw [hx'.fderiv_eq] at ht
    have h₁ : ∑ i, fderiv ℝ φ x (b i) * p i (G x) = fderiv ℝ φ x (G x) := by
      conv => rhs; rw [← b.sum_repr (G x), map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
    have h₂ : ∑ i, lineDeriv ℝ (p i ∘ G) x (b i) =
        LinearMap.trace ℝ E (fderiv ℝ G x).toLinearMap := by
      rw [LinearMap.trace_eq_matrix_trace ℝ b]
      unfold Matrix.trace
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
      exact (((p i).hasFDerivAt.comp x hd.hasFDerivAt).hasLineDerivAt (b i)).lineDeriv
    unfold g pairing
    rw [Finset.sum_add_distrib, h₁, ← Finset.mul_sum, h₂, hx'.eq_of_nhds]
    gcongr
    exact hφ.nonneg x
  · simp [pair_out hx, g, fderiv_of_notMem_tsupport ℝ hx,
      image_eq_zero_of_notMem_tsupport hx]

/-- Pointwise divergence, including differentiability. -/
def HasDivAt (F : E → E) (t : ℝ) (x : E) : Prop :=
  DifferentiableAt ℝ F x ∧ LinearMap.trace ℝ E (fderiv ℝ F x).toLinearMap = t

section
omit [FiniteDimensional ℝ E]
variable {t u : ℝ} {x : E}

lemma HasDivAt.differentiableAt (h : HasDivAt F t x) : DifferentiableAt ℝ F x := h.1

lemma HasDivAt.trace (h : HasDivAt F t x) :
    LinearMap.trace ℝ E (fderiv ℝ F x).toLinearMap = t := h.2

lemma HasDivAt.of_hasFDerivAt {L : E →L[ℝ] E} (h : HasFDerivAt F L x) :
    HasDivAt F (LinearMap.trace ℝ E L.toLinearMap) x :=
  ⟨h.differentiableAt, by rw [h.fderiv]⟩

lemma HasDivAt.const (v : E) (x : E) : HasDivAt (fun _ => v) 0 x :=
  ⟨differentiableAt_const _, by simp⟩

lemma HasDivAt.add (h : HasDivAt F t x) (k : HasDivAt G u x) :
    HasDivAt (fun y => F y + G y) (t + u) x := by
  change HasDivAt (F + G) _ _
  refine ⟨h.1.add k.1, ?_⟩
  rw [(h.1.hasFDerivAt.add k.1.hasFDerivAt).fderiv, ← h.2, ← k.2, ← map_add]
  rfl

lemma HasDivAt.smul (h : HasDivAt F t x) (r : ℝ) :
    HasDivAt (fun y => r • F y) (r * t) x := by
  have hd := h.1.hasFDerivAt.const_smul r
  change HasDivAt (r • F) _ _
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv, ← h.2, ← smul_eq_mul, ← map_smul]
  rfl

lemma HasDivAt.neg (h : HasDivAt F t x) : HasDivAt (fun y => -F y) (-t) x := by
  simpa using h.smul (-1)

lemma HasDivAt.sub (h : HasDivAt F t x) (k : HasDivAt G u x) :
    HasDivAt (fun y => F y - G y) (t - u) x := by
  simp only [sub_eq_add_neg]; exact h.add k.neg

lemma HasDivAt.sum {ι : Type*} {s : Finset ι} {F : ι → E → E} {c : ι → ℝ}
    (h : ∀ i ∈ s, HasDivAt (F i) (c i) x) :
    HasDivAt (fun y => ∑ i ∈ s, F i y) (∑ i ∈ s, c i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact HasDivAt.const _ _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact HasDivAt.add (h _ (by simp)) (ih fun j hj => h _ (by simp [hj]))

lemma HasDivAt.congr (h : HasDivAt F t x) (he : F =ᶠ[𝓝 x] G) :
    HasDivAt G t x :=
  ⟨h.1.congr_of_eventuallyEq he.symm, by rw [← he.fderiv_eq, h.2]⟩
end

lemma HasDivAt.rankOne {x : E} {L : E →L[ℝ] ℝ} (h : HasFDerivAt c L x) (v : E) :
    HasDivAt (fun y => c y • v) (L v) x := by
  have hd := h.smul_const v
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  exact LinearMap.trace_smulRight L.toLinearMap v

lemma of_contDiff (hF : ContDiff ℝ 1 F) (hc : ContinuousOn c Ω)
    (h : ∀ x ∈ Ω, HasDivAt F (c x) x) : DivBound Ω F c :=
  of_ae hF.locallyLipschitz.locallyLipschitzOn hc (by
    intro _ _ μ _
    exact Eventually.of_forall fun x hx => (h x (interior_subset hx)).trace.le)

lemma const (v : E) : DivBound Ω (fun _ => v) (fun _ => 0) :=
  of_contDiff contDiff_const continuousOn_const (fun _ _ => HasDivAt.const _ _)

lemma rankOne (hc : ContDiff ℝ 1 c) (v : E) :
    DivBound Ω (fun x => c x • v) (fun x => fderiv ℝ c x v) :=
  of_contDiff (hc.smul contDiff_const)
    (((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn)
    (fun x _ => .rankOne (hc.differentiable one_ne_zero x).hasFDerivAt v)

end OAI.NumberTheory.BSD.RADCOM.DivBound
