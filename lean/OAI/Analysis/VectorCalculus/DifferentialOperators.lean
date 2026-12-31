module

public import OAI.Analysis.VectorCalculus.PartialDerivatives
public import OAI.Analysis.VectorCalculus.MatrixIdentities
import OAI.Analysis.NormEstimates.Triangle
import Mathlib.Analysis.InnerProductSpace.Calculus

open OAI.Analysis.NormEstimates OAI.Combinatorics.Fin

namespace OAI.Analysis

@[expose] public noncomputable section

namespace VectorCalculus
open Filter Topology
open scoped FastVector FastNormed ContDiff

theorem tsupport_of_local {X E F : Type*} [TopologicalSpace X] [Zero E] [Zero F]
    {f : X → E} {g : X → F} (h : ∀ x, (f =ᶠ[𝓝 x] 0) → g x = 0) : tsupport g ⊆ tsupport f :=
  closure_minimal (Function.support_subset_iff'.mpr fun x hx =>
    h x (notMem_tsupport_iff_eventuallyEq.mp hx)) (isClosed_tsupport _)

-- Convenient e.g. in conjunction with `VectorCalculus.IsDiffOp.support_subset`.
open Metric Function in
lemma support_subset_closedBall_zero_iff
    {E F : Type*} [SeminormedAddGroup E] [Zero F] {f : E → F} {r : ℝ} :
    support f ⊆ closedBall 0 r ↔ ∀ ⦃x⦄, r < ‖x‖ → f x = 0 := by
  rw [support_subset_iff']
  simp

section

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {E F : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]

/-- Symbol with no i-factor; also occurs in the product rule. -/
def diffSym (A : Fin d → E →L[𝕜] F) (ξ : V d 𝕜) : E →L[𝕜] F :=
  ∑ i, ξ i • A i

theorem diffSym_apply (A : Fin d → E →L[𝕜] F) (ξ : V d 𝕜) (u : E) :
    diffSym A ξ u = ∑ i, ξ i • A i u := sum_apply ..

private theorem sym_of_linear (A : Fin d → E →L[𝕜] F) (u : E) (L : V d 𝕜 →L[𝕜] F)
    (h : ∀ i, A i u = L (unitVec i)) (ξ : V d 𝕜) : diffSym A ξ u = L ξ := by
  conv_rhs => rw [← sum_unitVec ξ]
  simp only [diffSym_apply, h, map_sum, map_smul]

variable [NormedSpace ℝ E]

def diffOp (A : Fin d → E →L[𝕜] F) (f : V d → E) (x : V d) : F :=
  ∑ i, A i (partialDeriv i f x)

/-- Certificate of the coefficients of a first-order operator, with a bound. -/
structure IsDiffOp (D : (V d → E) → V d → F) (A : Fin d → E →L[𝕜] F)
    (C : ℝ := 1) : Prop where
  eq : D = diffOp A
  le : ∀ i, ‖A i‖ ≤ C

namespace IsDiffOp

variable {D : (V d → E) → V d → F} {A : Fin d → E →L[𝕜] F} {C : ℝ}
  {f g : V d → E} {x : V d} (h : IsDiffOp D A C)
include h

/-! ## Basic bounds and locality -/

theorem apply (f : V d → E) (x : V d) :
    D f x = ∑ i, A i (partialDeriv i f x) := by rw [h.eq]; rfl

theorem norm_le (f : V d → E) (x : V d) :
    ‖D f x‖ ≤ ∑ i, C * ‖partialDeriv i f x‖ := by
  rw [h.apply]
  exact norm_sum_le_of_le _ fun i _ => (A i).le_of_opNorm_le (h.le i) _

theorem const (c : E) (x : V d) : D (fun _ => c) x = 0 := by simp [h.apply]

theorem zero : D 0 = 0 := funext (h.const 0)

theorem congr (e : f =ᶠ[𝓝 x] g) : D f x = D g x := by
  simp_rw [h.apply, partialDeriv_eq_of_eventuallyEq e]

theorem _root_.OAI.Analysis.VectorCalculus.eventuallyEq_diffOp (e : f =ᶠ[𝓝 x] g) :
    D f =ᶠ[𝓝 x] D g :=
  e.eventuallyEq_nhds.mono fun _ => h.congr

theorem tsupport_subset : tsupport (D f) ⊆ tsupport f :=
  tsupport_of_local fun x hx => by rw [h.congr hx, h.zero]; rfl

theorem _root_.OAI.Analysis.VectorCalculus.hasCompactSupport_diffOp (hf : HasCompactSupport f) :
    HasCompactSupport (D f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) h.tsupport_subset

open Function in
lemma support_subset {s} (hs : IsClosed s)
    {f} (hf : support f ⊆ s) : support (D f) ⊆ s :=
  (subset_tsupport _).trans (h.tsupport_subset.trans (closure_minimal hf hs))

/-! ## Algebraic operations -/

theorem neg (f : V d → E) (x : V d) :
    D (fun y => -f y) x = -D f x := by simp [h.apply, partialDeriv_neg]

theorem neg_pi (f : V d → E) : D (-f) = -(D f) := funext (h.neg f)

theorem add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    D (fun y => f y + g y) x = D f x + D g x := by
  simp [h.apply, partialDeriv_add _ hf hg, Finset.sum_add_distrib]

theorem add_pi (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    D (f + g) x = D f x + D g x := h.add hf hg

theorem sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    D (fun y => f y - g y) x = D f x - D g x := by
  simp_rw [sub_eq_add_neg, h.add hf hg.fun_neg, h.neg]

theorem sub_pi (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    D (f - g) x = D f x - D g x := h.sub hf hg

theorem sum {ι : Type*} {s : Finset ι} {u : ι → V d → E}
    (hu : ∀ a ∈ s, DifferentiableAt ℝ (u a) x) :
    D (fun y => ∑ a ∈ s, u a y) x = ∑ a ∈ s, D (u a) x := by
  simp_rw [h.apply, partialDeriv_sum _ hu, map_sum]
  rw [Finset.sum_comm]

theorem const_smul (c : 𝕜) (f : V d → E) (x : V d) :
    D (fun y => c • f y) x = c • D f x := by
  simp [h.apply, partialDeriv_const_smul, Finset.smul_sum]

theorem const_smul_pi (c : 𝕜) (f : V d → E) : D (c • f) = c • D f :=
  funext (h.const_smul c f)

theorem smul {c : V d → 𝕜} (hc : DifferentiableAt ℝ c x) (hf : DifferentiableAt ℝ f x) :
    D (fun y => c y • f y) x = diffSym A (grad c x) (f x) + c x • D f x := by
  simp [h.apply, partialDeriv_smul _ hc hf,
    Finset.sum_add_distrib, diffSym_apply, grad, Finset.smul_sum]

theorem comp_add_left (f : V d → E) (b x : V d) :
    D (fun y => f (b + y)) x = D f (b + x) := by simp_rw [h.apply, partialDeriv_comp_add_left]

theorem comp_add_right (f : V d → E) (b x : V d) :
    D (fun y => f (y + b)) x = D f (x + b) := by simp_rw [h.apply, partialDeriv_comp_add_right]

variable [NormedSpace ℝ F] {m n : ℕ∞ω}

theorem restrict : IsDiffOp D (fun i => (A i).restrictScalars ℝ) C :=
  ⟨h.eq, fun i => by rw [ContinuousLinearMap.norm_restrictScalars]; exact h.le i⟩

theorem comp_smul (f : V d → E) (r : ℝ) (x : V d) :
    D (fun y => f (r • y)) x = r • D f (r • x) := by
  simp_rw [h.restrict.apply, partialDeriv_comp_smul, map_smul, Finset.smul_sum]

/-! ## Smoothness and commutation -/

theorem _root_.OAI.Analysis.VectorCalculus.contDiffAt_diffOp
    (hf : ContDiffAt ℝ n f x) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (D f) x := by
  rw [h.eq]
  exact ContDiffAt.sum fun i _ =>
    ((A i).restrictScalars ℝ).contDiff.contDiffAt.comp _ (contDiffAt_partialDeriv hf i hmn)

theorem _root_.OAI.Analysis.VectorCalculus.contDiff_diffOp (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (D f) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_diffOp (hf := hf.contDiffAt) h hmn

theorem iteratedPartialDeriv_comm (is : List (Fin d)) (hf : ContDiffAt ℝ (is.length + 1) f x) :
    iteratedPartialDeriv is (D f) x = D (iteratedPartialDeriv is f) x := by
  have hd (i) : ContDiffAt ℝ is.length (fun y => A i (partialDeriv i f y)) x :=
    ((A i).restrictScalars ℝ).contDiff.contDiffAt.comp _ (contDiffAt_partialDeriv hf i le_rfl)
  rw [h.eq]
  unfold diffOp
  rw [iteratedPartialDeriv_sum is (fun i _ => hd i)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [iteratedPartialDeriv_clm is (A i) (contDiffAt_partialDeriv hf i le_rfl),
      iteratedPartialDeriv_partialDeriv is i hf]

theorem partialDeriv_comm (i : Fin d) (hf : ContDiffAt ℝ 2 f x) :
    partialDeriv i (D f) x = D (partialDeriv i f) x :=
  h.iteratedPartialDeriv_comm [i] (by norm_num; exact hf)

theorem uncurry {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → V d → E} {p : P} {k : ℕ∞ω} (hf : ContDiffAt ℝ n (Function.uncurry f) (p, x))
    (hkn : k + 1 ≤ n) :
    ContDiffAt ℝ k (Function.uncurry (fun q => D (f q))) (p, x) := by
  rw [h.eq]
  exact ContDiffAt.sum (s := Finset.univ) fun i _ =>
    ((A i).restrictScalars ℝ).contDiff.contDiffAt.comp _ (contDiffAt_uncurry_partialDeriv hf i hkn)

end IsDiffOp

end

/-! ## Contraction with a derivative -/

section

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
  (A : Fin d → E →L[𝕜] F)

/-- Contract the coefficients with a derivative tensor. -/
def diffCLM : (V d →L[ℝ] E) →L[ℝ] F :=
  ∑ i, ((A i).restrictScalars ℝ).comp (ContinuousLinearMap.apply ℝ E (unitVec i))

theorem diffCLM_apply (M : V d →L[ℝ] E) :
    diffCLM A M = ∑ i, A i (M (unitVec i)) :=
  sum_apply ..

theorem diffOp_eq (f : V d → E) (x : V d) :
    diffOp A f x = diffCLM A (fderiv ℝ f x) :=
  (diffCLM_apply ..).symm

variable {A}

open ContinuousLinearMap in
/-- Contraction with the spatial block of a derivative. -/
def diffCLMRight (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    (A : Fin d → E →L[𝕜] F) : (P × V d →L[ℝ] E) →L[ℝ] F :=
  (diffCLM A).comp ((inr ℝ P (V d)).precomp E)

namespace IsDiffOp
variable {D : (V d → E) → V d → F} {C : ℝ} (h : IsDiffOp D A C)
include h

theorem clm_eq (f : V d → E) (x : V d) :
    D f x = diffCLM A (fderiv ℝ f x) := by rw [h.eq, diffOp_eq]

theorem norm_diffCLM : ‖diffCLM A‖ ≤ d * C := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => C) ?_).trans_eq (by simp))
  intro i _
  exact comp_bound_left (h.restrict.le i) (norm_apply_unitVec_le ..)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem clm_right {f : P → V d → E} {p x}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (p, x)) :
    D (f p) x = diffCLMRight P A (fderiv ℝ (Function.uncurry f) (p, x)) :=
  (h.clm_eq ..).trans (congrArg _ (hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_right p x)).fderiv)

variable (P)
open ContinuousLinearMap in
theorem norm_diffCLMRight : ‖diffCLMRight P A‖ ≤ d * C :=
  comp_bound_left h.norm_diffCLM ((norm_precomp_le ..).trans (norm_inr_le_one ..))

end IsDiffOp

end

/-! ## Coefficients and symbols -/

section

variable {d m : ℕ} {𝕜 : Type} [RCLike 𝕜]

@[simp] theorem gradCoeff_apply (i : Fin d) (c : 𝕜) : gradCoeff i c = c • unitVec i := rfl

@[simp] theorem divgCoeff_apply (i : Fin d) (v : V d 𝕜) : divgCoeff i v = v i := rfl

@[simp] theorem curlCoeff_apply (i : Fin 3) (v : V 3 𝕜) :
    curlCoeff i v = cross (unitVec i) v := rfl

@[simp] theorem jacCoeff_apply (i : Fin d) (v : V m 𝕜) :
    jacCoeff i v = outer v (unitVec i) := rfl

@[simp] theorem matDivCoeff_apply (i : Fin d) (A : Mat m d 𝕜) :
    matDivCoeff i A = A (unitVec i) := rfl

@[simp] theorem grad_apply (f : V d → 𝕜) (x : V d) (i : Fin d) :
    grad f x i = partialDeriv i f x := rfl

@[simp] theorem mentry_jacobian (f : V d → V m 𝕜) (x : V d) (i : Fin m) (j : Fin d) :
    mentry (jacobian f x) i j = partialDeriv j f x i := mentry_matOf _ _ _

@[simp] theorem jacobian_unitVec (f : V d → V m 𝕜) (x : V d) (i : Fin d) :
    jacobian f x (unitVec i) = partialDeriv i f x := by
  ext j
  exact mentry_jacobian f x j i

theorem jacobian_eq_fderiv (f : V d → V m) (x : V d) :
    jacobian f x = fderiv ℝ f x :=
  mat_ext (mentry_jacobian f x)

variable {n : ℕ} in
@[simp] theorem mtrace_jacobian (u : V n → V n 𝕜) (x : V n) :
    mtrace (jacobian u x) = coordDivergence u x := by simp [mtrace, coordDivergence]

theorem grad_op : IsDiffOp (grad (d := d) (𝕜 := 𝕜)) gradCoeff where
  eq := by
    funext f x
    exact (sum_unitVec (grad f x)).symm
  le i := opNorm_le_one_iff.mpr (by simp [norm_smul])

theorem coordDivergence_op : IsDiffOp (coordDivergence (d := d) (𝕜 := 𝕜)) divgCoeff where
  eq := rfl
  le i := norm_euc_proj_le i

theorem curl_apply_fin (f : R3 → V 3 𝕜) (x : R3) (i : Fin 3) :
    curl f x i = partialDeriv (i + 1) f x (i + 2) - partialDeriv (i + 2) f x (i + 1) := by
  cases i using cases_fin_three <;> rfl

theorem curl_op : IsDiffOp (curl (𝕜 := 𝕜)) curlCoeff where
  eq := by
    funext f x
    ext i
    simp [curl_apply_fin, diffOp, WithLp.ofLp_sum, Finset.sum_apply, cross_apply_fin,
      Finset.sum_sub_distrib]
  le i := opNorm_le_one_iff.mpr fun v => (norm_cross_le (unitVec i) v).trans_eq (by simp)

theorem jacobian_op : IsDiffOp (jacobian (n := d) (m := m) (𝕜 := 𝕜)) jacCoeff where
  eq := by
    funext f x
    simpa only [diffOp, jacCoeff_apply, jacobian_unitVec] using (sum_outer (jacobian f x)).symm
  le i := opNorm_le_one_iff.mpr (by simp [norm_outer])

theorem matrixDivergence_op : IsDiffOp (matrixDivergence (n := d) (m := m) (𝕜 := 𝕜)) matDivCoeff where
  eq := rfl
  le _ := norm_apply_unitVec_le ..

@[simp] theorem gradSym (ξ : V d 𝕜) (c : 𝕜) :
    diffSym gradCoeff ξ c = c • ξ :=
  sym_of_linear _ c (c • ContinuousLinearMap.id 𝕜 _) (fun _ => rfl) ξ

@[simp] theorem divgSym (ξ v : V d 𝕜) :
    diffSym divgCoeff ξ v = dot ξ v :=
  diffSym_apply ..

@[simp] theorem curlSym (ξ v : V 3 𝕜) :
    diffSym curlCoeff ξ v = cross ξ v :=
  sym_of_linear _ v ((crossCLM 𝕜).flip v) (fun _ => rfl) ξ

@[simp] theorem jacSym (ξ : V d 𝕜) (v : V m 𝕜) :
    diffSym jacCoeff ξ v = outer v ξ :=
  sym_of_linear _ v (outerCLM 𝕜 v) (fun _ => rfl) ξ

@[simp] theorem matDivSym (ξ : V d 𝕜) (A : Mat m d 𝕜) :
    diffSym matDivCoeff ξ A = A ξ :=
  sym_of_linear _ A A (fun _ => rfl) ξ

variable {E : Type*} [NormedAddCommGroup E]

def pdCoeff (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 E] (i j : Fin d) : E →L[𝕜] E :=
  if j = i then .id _ _ else 0

theorem partialDeriv_op [NormedSpace ℝ E] (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 E] (i : Fin d) :
    IsDiffOp (partialDeriv (E := E) i) (pdCoeff 𝕜 i) where
  eq := by
    funext f x
    simp [diffOp, pdCoeff, apply_ite, ite_apply]
  le j := opNorm_le_one_iff.mpr (by by_cases h : j = i <;> simp [pdCoeff, h])

/-! ## Shorthands for smoothness -/

variable {k n : ℕ∞ω}

theorem contDiffAt_grad {f : V d → 𝕜} {x : V d} (hf : ContDiffAt ℝ n f x)
    (h : k + 1 ≤ n) : ContDiffAt ℝ k (grad f) x :=
  contDiffAt_diffOp (hf := hf) grad_op h

theorem contDiff_grad {f : V d → 𝕜} (hf : ContDiff ℝ n f) (h : k + 1 ≤ n) :
    ContDiff ℝ k (grad f) :=
  contDiff_diffOp (hf := hf) grad_op h

theorem contDiffAt_coordDivergence {f : V d → V d 𝕜} {x : V d} (hf : ContDiffAt ℝ n f x)
    (h : k + 1 ≤ n) : ContDiffAt ℝ k (coordDivergence f) x :=
  contDiffAt_diffOp (hf := hf) coordDivergence_op h

theorem contDiff_coordDivergence {f : V d → V d 𝕜} (hf : ContDiff ℝ n f) (h : k + 1 ≤ n) :
    ContDiff ℝ k (coordDivergence f) :=
  contDiff_diffOp (hf := hf) coordDivergence_op h

theorem contDiffAt_curl {f : V 3 → V 3 𝕜} {x : V 3} (hf : ContDiffAt ℝ n f x)
    (h : k + 1 ≤ n) : ContDiffAt ℝ k (curl f) x :=
  contDiffAt_diffOp (hf := hf) curl_op h

theorem contDiff_curl {f : V 3 → V 3 𝕜} (hf : ContDiff ℝ n f) (h : k + 1 ≤ n) :
    ContDiff ℝ k (curl f) :=
  contDiff_diffOp (hf := hf) curl_op h

theorem contDiffAt_jacobian {f : V d → V m 𝕜} {x : V d} (hf : ContDiffAt ℝ n f x)
    (h : k + 1 ≤ n) : ContDiffAt ℝ k (jacobian f) x :=
  contDiffAt_diffOp (hf := hf) jacobian_op h

theorem contDiff_jacobian {f : V d → V m 𝕜} (hf : ContDiff ℝ n f) (h : k + 1 ≤ n) :
    ContDiff ℝ k (jacobian f) :=
  contDiff_diffOp (hf := hf) jacobian_op h

theorem contDiffAt_matrixDivergence {f : V d → Mat m d 𝕜} {x : V d} (hf : ContDiffAt ℝ n f x)
    (h : k + 1 ≤ n) : ContDiffAt ℝ k (matrixDivergence f) x :=
  contDiffAt_diffOp (hf := hf) matrixDivergence_op h

theorem contDiff_matrixDivergence {f : V d → Mat m d 𝕜} (hf : ContDiff ℝ n f) (h : k + 1 ≤ n) :
    ContDiff ℝ k (matrixDivergence f) :=
  contDiff_diffOp (hf := hf) matrixDivergence_op h

end

/-! ## Example: radial gradients -/

variable {d : ℕ} {x : V d} {F : ℝ → ℝ} {s : ℝ}

theorem grad_radial_sq (h : HasDerivAt F s (‖x‖ ^ 2)) :
    grad (fun y => F (‖y‖ ^ 2)) x = (2 * s) • x := by
  ext i
  refine (partialDeriv_eq_of_hasFDerivAt
    (h.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt) i).trans ?_
  simp [← dot_eq_inner, mul_assoc, mul_left_comm (2 : ℝ)]

theorem grad_radial (hx : x ≠ 0) (h : HasDerivAt F s ‖x‖) :
    grad (fun y => F ‖y‖) x = (s / ‖x‖) • x := by
  rw [← Real.sqrt_sq (norm_nonneg x)] at h
  have hf := grad_radial_sq (x := x)
    (h.comp _ (Real.hasDerivAt_sqrt (by positivity)))
  simp [Real.sqrt_sq] at hf
  rw [hf]
  ring_nf

end VectorCalculus

end

end OAI.Analysis
