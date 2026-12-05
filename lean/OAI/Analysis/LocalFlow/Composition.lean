module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.ContinuousMap.Compact

/-! Smooth maps act smoothly by composition on continuous maps from a compact space. -/

@[expose] public section

open Filter Function Set Metric Asymptotics
open scoped Topology ContDiff

noncomputable section

namespace OAI.Analysis.LocalFlow

variable {X E F : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def pointwiseApply (L : C(X, E →L[ℝ] F)) : C(X, E) →L[ℝ] C(X, F) :=
  let A : C(X, E) →ₗ[ℝ] C(X, F) := {
    toFun p := ⟨fun x => L x (p x), by fun_prop⟩
    map_add' p q := ContinuousMap.ext fun i => map_add (L i) (p i) (q i)
    map_smul' c p := ContinuousMap.ext fun i => map_smul (L i) c (p i) }
  A.mkContinuous ‖L‖ (fun p => ((A p).norm_le (by positivity)).mpr (fun x =>
    calc
      _ ≤ ‖L x‖ * ‖p x‖ := ContinuousLinearMap.le_opNorm ..
      _ ≤ _ := by gcongr; exacts [L.norm_coe_le_norm x, p.norm_coe_le_norm x]))

def pointwiseApplyL : C(X, E →L[ℝ] F) →L[ℝ] (C(X, E) →L[ℝ] C(X, F)) :=
  let f : C(X, E →L[ℝ] F) →ₗ[ℝ] (C(X, E) →L[ℝ] C(X, F)) := {
    toFun := pointwiseApply
    map_add' f g := by ext; rfl
    map_smul' c f := by ext; rfl }
  f.mkContinuous 1 (fun L : C(X, E →L[ℝ] F) => (by
    change ‖pointwiseApply L‖ ≤ _
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro p
    refine ((pointwiseApply L p).norm_le (by positivity)).mpr ?_
    intro x
    change ‖L x (p x)‖ ≤ _
    calc
      _ ≤ ‖L x‖ * ‖p x‖ := ContinuousLinearMap.le_opNorm ..
      _ ≤ _ := by gcongr; exacts [L.norm_coe_le_norm x, p.norm_coe_le_norm x]))

@[simp]
lemma pointwiseApplyL_apply (L : C(X, E →L[ℝ] F)) (u x) :
    pointwiseApplyL L u x = L x (u x) := rfl

lemma norm_eval_le_one (x : X) : ‖(ContinuousMap.evalCLM ℝ x : C(X, E) →L[ℝ] E)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    (fun p => by rw [one_mul]; exact p.norm_coe_le_norm _)

def postcompose {f : E → F} (hf : Continuous f) : C(X, E) → C(X, F) := (⟨f, hf⟩ : C(E, F)).comp

omit [CompactSpace X] [NormedSpace ℝ E] [NormedSpace ℝ F] in
@[simp]
lemma postcompose_apply {f : E → F} (h : Continuous f) (p : C(X, E)) (x) :
    postcompose h p x = f (p x) := rfl

omit [CompactSpace X] [NormedSpace ℝ E] [NormedSpace ℝ F] in
@[fun_prop]
lemma continuous_postcompose {f : E → F} (hf : Continuous f) :
    Continuous (postcompose (X := X) hf) :=
  ContinuousMap.continuous_postcomp _

/-- The derivative of postcomposition acts by pointwise application of the derivative. -/
theorem hasFDerivAt_postcompose {f : E → F} (p : C(X, E)) (hf : ContDiff ℝ ∞ f) :
    HasFDerivAt (postcompose hf.continuous)
      (pointwiseApplyL (postcompose ((hf.fderiv_right (m := ∞) (by simp)).continuous) p)) p := by
  classical
  let g := fun x => fderiv ℝ f x
  let h : Continuous g := (hf.fderiv_right (m := ∞) (by simp)).continuous
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  have A : Continuous fun q : C(X, E) => ‖postcompose h q - postcompose h p‖ :=
    ((continuous_postcompose h).sub continuous_const).norm
  have HC : ‖postcompose h p - postcompose h p‖ < c := by simpa using hc
  obtain ⟨w, o, u⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (A.continuousAt (x := p) |>.eventually (gt_mem_nhds HC))
  filter_upwards [closedBall_mem_nhds p o] with r hr
  refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
  intro x
  let L : C(X, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ x
  let B : C(X, E) → F := f ∘ L
  have U (z : C(X, E)) : HasFDerivAt B ((g (z x)).comp L) z :=
      ((hf.differentiable (by simp) (L z)).hasFDerivAt.comp _ L.hasFDerivAt)
  apply (convex_closedBall p w).norm_image_sub_le_of_norm_fderiv_le' (f := B)
    (φ := (g (p x)).comp L) ?_ ?_ (mem_closedBall_self o.le) hr
  · intro z _; exact (U z).differentiableAt
  intro z k; rw [(U z).fderiv, ← ContinuousLinearMap.sub_comp]
  have l : ‖(g (z x)) - g (p x)‖ < c :=
    lt_of_le_of_lt ((postcompose h z - postcompose h p).norm_coe_le_norm x) (u k)
  calc
    _ ≤ _ := ContinuousLinearMap.opNorm_comp_le ..
    _ ≤ c * 1 := mul_le_mul l.le (norm_eval_le_one x) (norm_nonneg _) hc.le
    _ = _ := mul_one _

universe u

lemma contDiff_nat_postcompose {K : Type u} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] (n : ℕ) {f : K → G} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ n (postcompose (X := X) h.continuous) := by
  induction n generalizing G f with
  | zero => rw [Nat.cast_zero]; exact contDiff_zero.mpr (continuous_postcompose h.continuous)
  | succ n ih =>
    rw [Nat.cast_add_one, contDiff_succ_iff_hasFDerivAt]
    let H : ContDiff ℝ ∞ (fderiv ℝ f) := (h.fderiv_right (m := ∞) (by simp))
    refine ⟨(pointwiseApplyL (E := K) (F := G) (X := X)) ∘ (postcompose H.continuous),
      ?_, fun x => hasFDerivAt_postcompose x h⟩
    exact ((pointwiseApplyL (E := K) (F := G) (X := X)).contDiff).comp (ih H)

theorem contDiff_postcompose {K G : Type u} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : K → G} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (postcompose (X := X) h.continuous) :=
  contDiff_infty.mpr fun n => contDiff_nat_postcompose n h

end OAI.Analysis.LocalFlow
