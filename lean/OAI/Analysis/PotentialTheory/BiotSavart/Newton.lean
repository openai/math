module

public import OAI.Analysis.PotentialTheory.BiotSavart.Riesz
public import OAI.Analysis.VectorCalculus.DifferentialOperators
import OAI.Analysis.VectorCalculus.Identities
import OAI.Analysis.Calculus.JointSpatial.Calculus
import OAI.Analysis.Calculus.JetBounds.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Newtonian potentials and Biot–Savart fields

Assume `[KernelTheory]`. Basic entry points:

* `biotSavart_eq_conv` and `bsKernel_bound`: for further estimates use dot notation,
  e.g. `(bsKernel_bound (𝕜 := ℝ)).log_bound` (see [Riesz.lean](Riesz.lean)).
* `curl_biotSavart`, `biotSavart_curl`, `biotSavart_tail_curl`.
* `newtonianPotential_eq_conv` and `newtonCLM_bound`.
* `coordLaplacian_newtonianPotential`.

For `biotSavart` applied to a curl, the off-diagonal kernel is `lerayKernel`.
Rather than a principal value formula plus a point mass, use
`biotSavart_tail_curl` (subtract a more localized Biot–Savart operator first;
the remaining kernel is smooth). The same applies to derivatives
of the velocity.

See also, below:

* Pointwise bounds for `biotSavart`, including `biotSavart_log_deriv` and `PotentialTheory.BiotSavart.JetBoundOn.biotSavart`.
* `curl_field_bound`: interior gradient estimate.
* `TailBS`: near and far field (`near_le`, `near_C1`, `jet`).
* `ImpulseTheory`: compact impulse lemma and directional estimates.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.PotentialTheory

@[expose] public noncomputable section

open Set Metric _root_.MeasureTheory
open scoped ContDiff

namespace BiotSavart

open scoped FastNormed FastVector

section
variable {𝕜 : Type} [RCLike 𝕜]

/-- Operator-valued Biot–Savart kernel: cross product with the gradient. -/
def bsKernel (L : ℝ) (x : R3) : V 3 𝕜 →L[ℝ] V 3 𝕜 :=
  (crossCLM 𝕜 (ofRealVec 𝕜 (grad (newtonKernel L) x))).restrictScalars ℝ

theorem biotSavart_eq_conv (L) (f : R3 → V 3 𝕜) : biotSavart L f = kconv (bsKernel L) f := rfl

/-- Off-diagonal kernel of `biotSavart L` applied to a curl.
Defined as `curl` of `bsKernel` acting on a constant vector. -/
def lerayKernel (L : ℝ) (x : R3) : V 3 𝕜 →L[ℝ] V 3 𝕜 :=
  diffCLM curlCoeff ∘L kd (bsKernel L) x

/-- Divergence counterpart of `bsKernel`. -/
def newtonDivKernel (L : ℝ) (x : R3) : V 3 𝕜 →L[ℝ] 𝕜 :=
  (dotCLM 𝕜 (ofRealVec 𝕜 (grad (newtonKernel L) x))).restrictScalars ℝ

def newtonDiv (L : ℝ) : (R3 → V 3 𝕜) → R3 → 𝕜 :=
  kconv (newtonDivKernel L)

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Newtonian kernel as an operator, for use with the convolution API. -/
def newtonCLM (L : ℝ) (x : R3) : E →L[ℝ] E :=
  newtonKernel L x • ContinuousLinearMap.id ℝ E

variable {E}

theorem newtonianPotential_eq_conv (L) (f : R3 → E) :
    newtonianPotential L f = kconv (newtonCLM E L) f := rfl

/-- Smooth error in the negative-Laplacian formula (with subtraction sign). -/
def newtonErrorOp (L : ℝ) (f : R3 → E) (x : R3) : E :=
  ∫ y, newtonError L (x - y) • f y

end

/-! ## Scaling -/

section Scaling

lemma newtonKernel_scale {r} (hr : 0 < r) (L : ℝ) (x) :
    newtonKernel (r * L) (r • x) = r⁻¹ * newtonKernel L x := by
  simp only [newtonKernel, norm_smul, Real.norm_of_nonneg hr.le,
    mul_div_mul_left _ _ hr.ne', mul_pos_iff_of_pos_left hr, mul_inv_rev]
  ring

variable {r : ℝ} {𝕜 : Type} [RCLike 𝕜]

private lemma fderiv_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hr : 0 < r) {f g : R3 → E} {a : ℝ} (h : ∀ x, f (r • x) = a • g x) (x) :
    fderiv ℝ f (r • x) = (r⁻¹ * a) • fderiv ℝ g x := by
  have he : (fun x => f (r • x)) = a • g := funext h
  rw [mul_smul, eq_inv_smul_iff₀ hr.ne', ← fderiv_comp_smul, he, fderiv_const_smul_field]
  rfl

private lemma partialDeriv_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hr : 0 < r) {f g : R3 → E} {a : ℝ} (h : ∀ x, f (r • x) = a • g x) (i) (x) :
    partialDeriv i f (r • x) = (r⁻¹ * a) • partialDeriv i g x := by
  rw [partialDeriv, fderiv_scale hr h]; rfl

lemma partialDeriv_newtonKernel_scale (hr : 0 < r) (L : ℝ) (i) (x) :
    partialDeriv i (newtonKernel (r * L))
      (r • x) = (r ^ 2)⁻¹ * partialDeriv i (newtonKernel L) x := by
  rw [sq, mul_inv_rev]
  exact partialDeriv_scale hr (a := r⁻¹) (newtonKernel_scale hr L) i x

lemma newtonError_scale (hr : 0 < r) (L : ℝ) (x) :
    newtonError (r * L) (r • x) = (r ^ 3)⁻¹ * newtonError L x := by
  by_cases hx : x = 0
  · simp [hx, newtonError]
  rw [newtonError, newtonError, ite_eq_right (smul_ne_zero hr.ne' hx), ite_eq_right hx,
    coordLaplacian, coordLaplacian, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ, mul_inv_rev]
  exact partialDeriv_scale hr (a := (r ^ 2)⁻¹) (partialDeriv_newtonKernel_scale hr L i) i x

lemma bsKernel_scale (hr : 0 < r) (L : ℝ) (x) :
    bsKernel (𝕜 := 𝕜) (r * L) (r • x) = (r ^ 2)⁻¹ • bsKernel L x := by
  have hg : grad (newtonKernel (r * L)) (r • x) = (r ^ 2)⁻¹ • grad (newtonKernel L) x := by
    ext i
    exact partialDeriv_newtonKernel_scale hr L i x
  rw [bsKernel, bsKernel, hg, map_smul, ContinuousLinearMap.map_smul_of_tower]
  rfl

lemma lerayKernel_scale (hr : 0 < r) (L : ℝ) (x) :
    lerayKernel (𝕜 := 𝕜) (r * L) (r • x) = (r ^ 3)⁻¹ • lerayKernel L x := by
  ext v : 1
  rw [lerayKernel, lerayKernel, kd, kd, fderiv_scale hr (bsKernel_scale hr L),
    pow_succ r 2, mul_inv_rev, ContinuousLinearMap.flip_smul,
    ContinuousLinearMap.comp_apply, smul_apply, map_smul]
  rfl

lemma biotSavart_scale (hr : 0 < r) (L) (f : R3 → V 3 𝕜) (x) :
    biotSavart (r * L) f (r • x) = r • biotSavart L (fun y => f (r • y)) x := by
  rw [biotSavart_eq_conv, biotSavart_eq_conv]
  unfold kconv
  have h := volume.integral_comp_smul_of_nonneg
    (fun y => bsKernel (r * L) (r • x - y) (f y)) r (hR := hr.le)
  rw [finrank_euclideanSpace_fin, eq_inv_smul_iff₀ (by positivity)] at h
  rw [← h]
  simp_rw [← smul_sub, bsKernel_scale hr, smul_apply, integral_smul]
  rw [smul_smul, show r ^ 3 * (r ^ 2)⁻¹ = r by field_simp]

lemma lerayTail_scale (hr : 0 < r) (L δ) (x) :
    kernelTail (lerayKernel (𝕜 := 𝕜)) (r * L) (r * δ) x =
      (r ^ 3)⁻¹ • kernelTail lerayKernel L δ (r⁻¹ • x) := by
  unfold kernelTail
  rw [Pi.sub_apply, Pi.sub_apply, smul_sub, ← lerayKernel_scale hr,
    ← lerayKernel_scale hr, smul_inv_smul₀ hr.ne']

end Scaling

/-! ## The core identities -/

/-- Package of elementary kernel bounds with an absolute constant. -/
structure NewtonEstimates (C : ℝ) : Prop where
  newtonKernel : RieszBound 2 C newtonKernel
  newtonError {L} (hL : 0 < L) (k) :
    JetBoundOn k 2 (L / C) (newtonError L) univ (C / L ^ 3)
  biotSavart {𝕜 : Type} [RCLike 𝕜] : RieszBound 1 C (bsKernel (𝕜 := 𝕜))
  divK {𝕜 : Type} [RCLike 𝕜] : RieszBound 1 C (newtonDivKernel (𝕜 := 𝕜))
  leray {𝕜 : Type} [RCLike 𝕜] : RieszBound 0 C (lerayKernel (𝕜 := 𝕜))

/-- Absolute constant for kernel bounds. -/
def newtonC : ℝ := Classical.epsilon NewtonEstimates

/-- Basic Newtonian estimates and identities. See also the derived results
below. Proved in `ProofBiot`. -/
class KernelTheory : Prop extends RieszTheory where
  newtonEst : NewtonEstimates newtonC
  newtonCLM_bound (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    RieszBound 2 newtonC (newtonCLM E)
  newtonError_zero {L} (hL : L ≤ 0) : newtonError L = 0
  newtonError_eq_zero {L x} (hx : ‖x‖ < L / 4 ∨ 3 * L / 8 < ‖x‖) : newtonError L x = 0
  integral_newtonError {L} (hL : 0 < L) : ∫ x, newtonError L x = 1
  bsKernel_zero_radius {𝕜 : Type} [RCLike 𝕜] {x} (hx : x ≠ 0) (u : V 3 𝕜) :
    bsKernel 0 x u = -(4 * Real.pi * ‖x‖ ^ 3)⁻¹ • cross (ofRealVec 𝕜 x) u
  coordLaplacian_newtonianPotential {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {f : R3 → E} (hf : ContDiff ℝ 1 f)
      {L} (hc : 0 < L ∨ HasCompactSupport f) :
    coordLaplacian (newtonianPotential L f) = -f + newtonErrorOp L f
  newtonianPotential_coordLaplacian {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {f : R3 → E} (hf : ContDiff ℝ 2 f)
      {L} (hc : 0 < L ∨ HasCompactSupport f) :
    newtonianPotential L (coordLaplacian f) = -f + newtonErrorOp L f
  smooth_newtonErrorOp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : R3 → E} (hf : Continuous f) (L) :
    ContDiff ℝ ∞ (newtonErrorOp L f)
  newtonErrorOp_annulus {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : R3 → E} (hf : Continuous f)
      {L} (hL : 0 < L) (x k)
      {A} (ha : 0 ≤ A) (hA : ∀ y, ‖x - y‖ ∈ Icc (L / 4) (3 * L / 8) → ‖f y‖ ≤ A) :
    JetBoundAt k 2 (L / newtonC) (newtonErrorOp L f) x (newtonC * A)
  newtonianPotential_diff {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {D : (R3 → E) → R3 → F} {A : Fin 3 → E →L[ℝ] F} {C}
      (hD : IsDiffOp D A C) {f} (hf : ContDiff ℝ 1 f)
      {L} (hc : 0 < L ∨ HasCompactSupport f) :
    newtonianPotential L (D f) = D (newtonianPotential L f)
  partialDeriv_newtonianPotential {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {f : R3 → E} (hf : Continuous f)
      {L} (hc : 0 < L ∨ HasCompactSupport f) (i x) :
    Integrable (fun y => partialDeriv i (newtonKernel L) (x - y) • f y) ∧
    partialDeriv i (newtonianPotential L f) x = ∫ y, partialDeriv i (newtonKernel L) (x - y) • f y
  curl_newtonianPotential {𝕜 : Type} [RCLike 𝕜] {f : R3 → V 3 𝕜} (hf : Continuous f)
      {L} (hc : 0 < L ∨ HasCompactSupport f) :
    curl (newtonianPotential L f) = biotSavart L f
  coordDivergence_newtonianPotential {𝕜 : Type} [RCLike 𝕜] {f : R3 → V 3 𝕜} (hf : Continuous f)
      {L} (hc : 0 < L ∨ HasCompactSupport f) :
    coordDivergence (newtonianPotential L f) = newtonDiv L f
  biotSavart_adjoint {𝕜 : Type} [RCLike 𝕜] {f g : R3 → V 3 𝕜} (hf : Continuous f) (hg : Continuous g)
      (hcf : HasCompactSupport f) {L} (hcg : 0 < L ∨ HasCompactSupport g) :
    ∫ x, dot (biotSavart L f x) (g x) = ∫ x, dot (f x) (biotSavart L g x)

export KernelTheory (newtonEst newtonCLM_bound newtonError_zero newtonError_eq_zero
  integral_newtonError bsKernel_zero_radius coordLaplacian_newtonianPotential
    newtonianPotential_coordLaplacian smooth_newtonErrorOp
  newtonErrorOp_annulus newtonianPotential_diff partialDeriv_newtonianPotential
    curl_newtonianPotential coordDivergence_newtonianPotential biotSavart_adjoint)

section
variable {E 𝕜 : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [RCLike 𝕜]

theorem newtonianPotential_zero (L) : newtonianPotential L (0 : R3 → E) = 0 := by
  funext; simp [newtonianPotential]

theorem biotSavart_zero (L) : biotSavart (𝕜 := 𝕜) L 0 = 0 := by
  funext; simp [biotSavart]

theorem biotSavart_smul (c : 𝕜) (f : R3 → V 3 𝕜) (L) :
    biotSavart L (c • f) = c • biotSavart L f := by
  funext x
  simp only [biotSavart, Pi.smul_apply, cross_smul_right, integral_smul]

theorem curl_formula {f g : R3 → V 3 𝕜} {e : R3 → V 3 𝕜}
    (h : ContDiff ℝ 2 g) (hlap : coordLaplacian g = -f + e) :
    curl (curl g) = f + grad (coordDivergence g) - e := by
  funext x
  rw [curl_curl h.contDiffAt, hlap, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.add_apply]
  abel

end

/-! ## Consequences -/

section
variable [KernelTheory] {𝕜 : Type} [RCLike 𝕜]

theorem newtonKernel_bound : RieszBound 2 newtonC newtonKernel := newtonEst.newtonKernel

theorem bsKernel_bound : RieszBound 1 newtonC (bsKernel (𝕜 := 𝕜)) := newtonEst.biotSavart

theorem newtonDivKernel_bound :
    RieszBound 1 newtonC (newtonDivKernel (𝕜 := 𝕜)) := newtonEst.divK
theorem lerayKernel_bound : RieszBound 0 newtonC (lerayKernel (𝕜 := 𝕜)) := newtonEst.leray

theorem newtonC_pos : 0 < newtonC := newtonKernel_bound.pos

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : R3 → E} {L : ℝ}

theorem contDiff_newtonianPotential {k : ℕ∞} (hf : ContDiff ℝ k f)
    (hc : 0 < L ∨ HasCompactSupport f) :
    ContDiff ℝ ((k + 1 : ℕ∞) : ℕ∞ω) (newtonianPotential L f) :=
  (newtonCLM_bound E).contDiff_conv_succ (by norm_num) hf hc

theorem contDiff_newtonianPotential_two (hf : ContDiff ℝ 1 f) (hc : 0 < L ∨ HasCompactSupport f) :
    ContDiff ℝ 2 (newtonianPotential L f) :=
  contDiff_newtonianPotential (k := 1) hf hc

theorem newtonianPotential_partialDeriv (hf : ContDiff ℝ 1 f) (hc : 0 < L ∨ HasCompactSupport f) (i) :
    newtonianPotential L (partialDeriv i f) = partialDeriv i (newtonianPotential L f) :=
  ((newtonCLM_bound E).partialDeriv_conv (by norm_num) hf hc i).symm

theorem newtonErrorOp_zero (hL : L ≤ 0) (f : R3 → E) : newtonErrorOp L f = 0 := by
  funext; simp [newtonErrorOp, newtonError_zero hL]

theorem newtonErrorOp_jetNorm (hf : Continuous f) (hL : 0 < L) (x k)
    {A} (hA : ∀ y ∈ closedBall x (3 * L / 8), ‖f y‖ ≤ A) :
    JetBoundAt k 2 (L / newtonC) (newtonErrorOp L f) x (newtonC * A) :=
  newtonErrorOp_annulus hf hL x k
    ((norm_nonneg _).trans (hA x (mem_closedBall_self (by positivity))))
    fun y hy => hA y (by rw [mem_closedBall', dist_eq_norm]; exact hy.2)

theorem coordLaplacian_newtonianPotential_zero_radius [CompleteSpace E] (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) : coordLaplacian (newtonianPotential 0 f) = -f := by
  rw [coordLaplacian_newtonianPotential hf (.inr hc), newtonErrorOp_zero le_rfl, add_zero]

end

variable {f g : R3 → V 3 𝕜} {L : ℝ}

theorem contDiff_biotSavart {k : ℕ∞} (hf : ContDiff ℝ k f)
    (hc : 0 < L ∨ HasCompactSupport f) : ContDiff ℝ k (biotSavart L f) := by
  simp only [biotSavart_eq_conv]
  exact bsKernel_bound.contDiff_conv zero_lt_one hf hc

lemma biotSavart_cont {D} (hD : 0 < D) (hf : Continuous f) :
    Continuous (biotSavart D f) :=
  (contDiff_biotSavart (k := 0) (by simpa using hf) (.inl hD)).continuous

/-- Joint continuity of spatial derivatives with varying cutoff. -/
lemma SpatialContDiffOn.biotSavart_vary {T : Type} [TopologicalSpace T]
    {I : Set T} {R} (hR : ∀ t ∈ I, 0 < R t) (hc : ContinuousOn R I)
    {n : ℕ∞} {f : T → R3 → V 3 𝕜}
    (hf : SpatialContDiffOn n f (I ×ˢ univ)) :
    SpatialContDiffOn n (fun t => biotSavart (R t) (f t)) (I ×ˢ univ) := by
  have hr : SpatialContDiffOn n (fun t _ => R t) (I ×ˢ (univ : Set R3)) :=
    cxOn_param (hc.comp continuousOn_fst fun _ hp => hp.1)
  have hi : SpatialContDiffOn n (fun t _ => (R t)⁻¹) (I ×ˢ (univ : Set R3)) :=
    cxOn_param ((hc.inv₀ fun t ht => (hR t ht).ne').comp continuousOn_fst fun _ hp => hp.1)
  have h : SpatialContDiffOn n (fun t => biotSavart 1 (fun y => f t (R t • y))) (I ×ˢ univ) :=
    (bsKernel_bound (𝕜 := 𝕜)).cx_conv zero_lt_one
      (hf.comp (hr.smul cxOn_id) fun _ hp => ⟨hp.1, trivial⟩) (.inl zero_lt_one)
  apply (hr.smul (h.comp (hi.smul cxOn_id) (fun _ hp => ⟨hp.1, trivial⟩))).congr
  intro t x hx
  filter_upwards with y
  rw [← biotSavart_scale (hR t hx.1), mul_one, smul_inv_smul₀ (hR _ hx.1).ne']

theorem biotSavart_partialDeriv (hf : ContDiff ℝ 1 f) (hc : 0 < L ∨ HasCompactSupport f) (i) :
    biotSavart L (partialDeriv i f) = partialDeriv i (biotSavart L f) := by
  simp only [biotSavart_eq_conv]
  exact (bsKernel_bound.partialDeriv_conv zero_lt_one hf hc i).symm

theorem newtonianPotential_grad {f : R3 → 𝕜} (hf : ContDiff ℝ 1 f)
    (hc : 0 < L ∨ HasCompactSupport f) :
      newtonianPotential L (grad f) = grad (newtonianPotential L f) :=
  newtonianPotential_diff grad_op.restrict hf hc

theorem newtonianPotential_coordDivergence (hf : ContDiff ℝ 1 f) (hc : 0 < L ∨ HasCompactSupport f) :
    newtonianPotential L (coordDivergence f) = coordDivergence (newtonianPotential L f) :=
  newtonianPotential_diff coordDivergence_op.restrict hf hc

theorem coordDivergence_biotSavart (hf : ContDiff ℝ 1 f) (hc : 0 < L ∨ HasCompactSupport f) :
    coordDivergence (biotSavart L f) = 0 := by
  rw [← curl_newtonianPotential hf.continuous hc]
  exact funext fun _ => coordDivergence_curl (contDiff_newtonianPotential_two hf hc).contDiffAt

theorem newtonianPotential_curl (hf : ContDiff ℝ 1 f) (hc : 0 < L ∨ HasCompactSupport f) :
    newtonianPotential L (curl f) = biotSavart L f :=
  (newtonianPotential_diff curl_op.restrict hf hc).trans (curl_newtonianPotential hf.continuous hc)

theorem biotSavart_curl (hf : ContDiff ℝ 1 f) (hc : 0 < L ∨ HasCompactSupport f) :
    biotSavart L (curl f) = curl (biotSavart L f) := by
  rw [← curl_newtonianPotential (contDiff_curl hf (show (0 : ℕ∞ω) + 1 ≤ 1 by simp)).continuous
    (hc.imp_right (hasCompactSupport_diffOp (hf := ·) curl_op)), newtonianPotential_curl hf hc]

theorem biotSavart_grad {f : R3 → 𝕜} (hf : ContDiff ℝ 1 f) (hc : 0 < L ∨ HasCompactSupport f) :
    biotSavart L (grad f) = 0 := by
  rw [← curl_newtonianPotential (contDiff_grad hf (show (0 : ℕ∞ω) + 1 ≤ 1 by simp)).continuous
    (hc.imp_right (hasCompactSupport_diffOp (hf := ·) grad_op)), newtonianPotential_grad hf hc]
  exact funext fun _ => curl_grad (contDiff_newtonianPotential_two hf hc).contDiffAt

theorem curl_biotSavart (hf : ContDiff ℝ 1 f) (hc : 0 < L ∨ HasCompactSupport f) :
    curl (biotSavart L f) = f + grad
      (newtonianPotential L (coordDivergence f)) - newtonErrorOp L f := by
  rw [← curl_newtonianPotential hf.continuous hc, newtonianPotential_coordDivergence hf hc]
  exact curl_formula (contDiff_newtonianPotential_two hf hc) (coordLaplacian_newtonianPotential hf hc)

theorem curl_biotSavart_zero_radius (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    curl (biotSavart 0 f) = f + grad (newtonianPotential 0 (coordDivergence f)) := by
  rw [curl_biotSavart hf (.inr hc), newtonErrorOp_zero le_rfl, sub_zero]

theorem biotSavart_near {x} (hc : Function.support f ⊆ closedBall x (L / 4)) :
    biotSavart L f x = biotSavart 0 f x := by
  rw [biotSavart_eq_conv, biotSavart_eq_conv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  by_cases hy : f y = 0
  · rw [hy, map_zero, map_zero]
  · rw [(bsKernel_bound (𝕜 := 𝕜)).near_le
      (show ‖x - y‖ ≤ L / 4 by rw [← dist_eq_norm]; exact mem_closedBall'.mp (hc hy))]

theorem curl_biotSavart_solenoidal (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hd : coordDivergence f = 0) : curl (biotSavart 0 f) = f := by
  rw [curl_biotSavart_zero_radius hf hc, hd, newtonianPotential_zero, grad_op.zero, add_zero]

theorem curl_biotSavart_pos (hf : ContDiff ℝ 1 f) (hd : coordDivergence f = 0) (hL : 0 < L) :
    curl (biotSavart L f) = f - newtonErrorOp L f := by
  rw [curl_biotSavart hf (.inl hL), hd, newtonianPotential_zero, grad_op.zero, add_zero]

theorem biotSavart_curl_pos (hf : ContDiff ℝ 1 f) (hd : coordDivergence f = 0) (hL : 0 < L) :
    biotSavart L (curl f) = f - newtonErrorOp L f := by
  rw [biotSavart_curl hf (.inl hL), curl_biotSavart_pos hf hd hL]

theorem biotSavart_add (hf : Continuous f) (hg : Continuous g)
    (hc : 0 < L ∨ HasCompactSupport f ∧ HasCompactSupport g) :
    biotSavart L (f + g) = biotSavart L f + biotSavart L g := by
  simp only [biotSavart_eq_conv]
  exact bsKernel_bound.conv_add zero_lt_one hf hg hc

theorem biotSavart_sub (hf : Continuous f) (hg : Continuous g)
    (hc : 0 < L ∨ HasCompactSupport f ∧ HasCompactSupport g) :
    biotSavart L (f - g) = biotSavart L f - biotSavart L g := by
  simp only [biotSavart_eq_conv]
  exact bsKernel_bound.conv_sub zero_lt_one hf hg hc

theorem biotSavart_curl_add
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : 0 < L ∨ HasCompactSupport f ∧ HasCompactSupport g) :
    biotSavart L (curl (f + g)) = biotSavart L (curl f) + biotSavart L (curl g) := by
  have h : curl (f + g) = curl f + curl g := funext fun _ =>
    curl_op.add (hf.differentiable (by simp) _) (hg.differentiable (by simp) _)
  rw [h]
  exact biotSavart_add (contDiff_curl hf (k := ∞)
    (by simp)).continuous (contDiff_curl hg (k := ∞) (by simp)).continuous
    (hc.imp_right fun p => ⟨hasCompactSupport_diffOp
      (hf := p.1) curl_op, hasCompactSupport_diffOp (hf := p.2) curl_op⟩)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : R3}

theorem biotSavart_congr (hL : 0 < L) (h : EqOn f g (closedBall x (3 * L / 8))) :
    biotSavart L f x = biotSavart L g x := by
  rw [biotSavart_eq_conv, biotSavart_eq_conv]
  exact bsKernel_bound.conv_congr hL h

theorem biotSavart_vanish (hL : 0 < L)
    (h : EqOn f 0 (closedBall x (3 * L / 8))) : biotSavart L f x = 0 := by
  rw [biotSavart_congr hL h, biotSavart_zero, Pi.zero_apply]

theorem newtonianPotential_vanish (hL : 0 < L) {f : R3 → E}
    (h : EqOn f 0 (closedBall x (3 * L / 8))) : newtonianPotential L f x = 0 := by
  rw [newtonianPotential_eq_conv, (newtonCLM_bound E).conv_congr hL h]
  simp [kconv]

/-! ## Leray: off-diagonal identity and tail splitting -/

theorem biotSavart_curl_off (hf : ContDiff ℝ 1 f) (hc : 0 < L ∨ HasCompactSupport f)
    (hx : x ∉ tsupport f) :
    biotSavart L (curl f) x = kconv (lerayKernel L) f x := by
  rw [biotSavart_curl hf hc, biotSavart_eq_conv, curl_op.clm_eq,
    (bsKernel_bound.away hf.continuous hc hx).2.2]
  exact ((diffCLM curlCoeff).integral_comp_comm
    (bsKernel_bound.kd.away hf.continuous hc hx).1).symm

theorem curl_biotSavart_tail (hf : Continuous f) (hc : 0 < L ∨ HasCompactSupport f)
    {r} (hr : 0 < r) :
    curl (kconv (kernelTail bsKernel L r) f) = kconv (kernelTail lerayKernel L r) f := by
  funext x
  rw [curl_op.clm_eq, (bsKernel_bound.fderiv_tail_conv hf hc hr).2, kconv,
    ← ContinuousLinearMap.integral_comp_comm _ (bsKernel_bound.kd.tail_int hf hc hr x)]
  exact integral_congr_ae (.of_forall fun y => map_sub (diffCLM curlCoeff) _ _)

theorem biotSavart_tail_curl (hf : ContDiff ℝ 1 f) (hc : 0 < L ∨ HasCompactSupport f)
    {r} (hr : 0 < r) :
    biotSavart L (curl f) = biotSavart r (curl f) + kconv (kernelTail lerayKernel L r) f := by
  rw [biotSavart_curl hf hc, biotSavart_curl hf (.inl hr),
    biotSavart_eq_conv, ← curl_biotSavart_tail hf.continuous hc hr,
    bsKernel_bound.split_conv zero_lt_one hf.continuous hc hr]
  funext x
  exact curl_op.add_pi
    ((contDiff_biotSavart (k := 1) hf (.inl hr)).differentiable (by simp) x)
    ((bsKernel_bound.fderiv_tail_conv hf.continuous hc hr).1.differentiable (by simp) x)

end

/-! ## Pointwise bounds -/

section

lemma biotSavart_ofRealVec (𝕜 : Type) [RCLike 𝕜] (L) (f : R3 → R3) (x) :
    biotSavart L (fun y => ofRealVec 𝕜 (f y)) x = ofRealVec 𝕜 (biotSavart L f x) := by
  let g := grad (newtonKernel L)
  change (∫ y, cross (ofRealVec 𝕜 (g (x - y))) (ofRealVec 𝕜 (f y))) =
    ofRealVec 𝕜 (∫ y, cross (g (x - y)) (f y))
  simp only [cross_ofRealVec]
  exact (ofRealVecLI 𝕜).integral_comp_comm (fun y => cross (g (x - y)) (f y))

lemma SeesAtMost.self {d : ℕ} {E : Type} [NormedAddCommGroup E] {L} (hL : 0 < L)
    {f : V d → E} {x} : SeesAtMost L L f x := .inl ⟨hL, by linarith⟩

variable [KernelTheory] {𝕜 : Type} [RCLike 𝕜] {L D A r B : ℝ} {x : R3}
  {f : R3 → V 3 𝕜} {k : ℕ} {σ ρ : ℝ}

lemma norm_biotSavart_seen (hD : 0 < D) (hs : SeesAtMost L D f x)
    (ha : ∀ y ∈ closedBall x D, ‖f y‖ ≤ A) :
    ‖biotSavart L f x‖ ≤ shellC 3 * newtonC * D * A := by
  rw [biotSavart_eq_conv]
  simpa only [Real.rpow_one, div_one] using bsKernel_bound.norm_conv_le zero_lt_one hD hs ha

lemma norm_biotSavart_local (hL : 0 < L) (ha : ∀ y ∈ closedBall x L, ‖f y‖ ≤ A) :
    ‖biotSavart L f x‖ ≤ shellC 3 * newtonC * L * A :=
  norm_biotSavart_seen hL (.self hL) ha

lemma jetNorm_biotSavart_seen (hf : ContDiff ℝ k f) (hD : 0 < D) (hs : SeesAtMost L D f x)
    (ha : JetBoundOn k σ ρ f (closedBall x D) A) :
    JetBoundAt k σ ρ (biotSavart L f) x (shellC 3 * newtonC * D * A) := by
  rw [biotSavart_eq_conv]
  simpa only [Real.rpow_one, div_one] using bsKernel_bound.jetNorm_conv zero_lt_one hf hD hs ha

lemma JetBoundOn.biotSavart (ha : JetBoundOn k σ ρ f univ A) (hL : 0 < L) :
    JetBoundOn k σ ρ (biotSavart L f) univ (shellC 3 * newtonC * L * A) :=
  fun _ _ => jetNorm_biotSavart_seen ha.contDiff hL (.self hL) (fun y _ => ha y trivial)

lemma biotSavart_log_deriv (hf : Differentiable ℝ f)
    (hs : SeesAtMost L D f x) (hr : 0 < r) (hD : r ≤ D)
    (ha : ∀ y, ‖f y‖ ≤ A) (hb : ∀ y, ‖fderiv ℝ f y‖ ≤ B) :
    ‖fderiv ℝ (biotSavart L f) x‖ ≤ singularC 3 newtonC * ((1 + Real.log (D / r)) * A + r * B) := by
  have lip (y) : dist (f x) (f y) ≤ B * dist x y ^ (1 : ℝ) := by
    rw [Real.rpow_one, dist_eq_norm, dist_eq_norm]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf z) (fun z _ => hb z) trivial trivial
  rw [biotSavart_eq_conv]
  simpa only [Real.rpow_one, div_one] using
    (bsKernel_bound.log_bound hf.continuous hs hr hD (fun y _ => ha y) zero_lt_one
      (fun y _ => lip y)).2

lemma biotSavart_log (hj : JetBoundOn 1 σ 1 f univ B)
    (hs : SeesAtMost L D f x) (hr : 0 < r) (hD : r ≤ D) (ha : ∀ y, ‖f y‖ ≤ A) :
    ‖fderiv ℝ (biotSavart L f) x‖ ≤ singularC 3 newtonC * ((1 + Real.log (D / r)) * A + r * B) :=
  biotSavart_log_deriv (hj.contDiff.differentiable (by norm_num)) hs hr hD ha
    (fun y => by simpa only [div_one] using (hj y trivial).fderiv_le zero_lt_one le_rfl)

end

/-! ## Collar bounds and interior estimate -/

section

private lemma collar_annulus {x y : R3} {L}
    (hx : ‖x‖ < L / 8) (hy : ‖x - y‖ ∈ Icc (L / 4) (3 * L / 8)) :
    L / 8 < ‖y‖ ∧ ‖y‖ < L / 2 := by
  constructor
  · linarith only [hy.1, hx, norm_sub_le x y]
  · have ht := norm_sub_le x (x - y)
    rw [sub_sub_cancel] at ht
    linarith only [hy.2, hx, ht]

variable [KernelTheory]

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {L : ℝ} {x : R3} {f g : R3 → E}

lemma collar_congr (hx : ‖x‖ < L / 8)
    (h : ∀ y, L / 8 < ‖y‖ → ‖y‖ < L / 2 → f y = g y) :
    newtonErrorOp L f x = newtonErrorOp L g x := by
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : ‖x - y‖ < L / 4 ∨ 3 * L / 8 < ‖x - y‖
  · simp only [newtonError_eq_zero hy, zero_smul]
  beta_reduce
  push Not at hy
  obtain ⟨hl, hu⟩ := collar_annulus hx hy
  rw [h y hl hu]

lemma collar_zero (hx : ‖x‖ < L / 8)
    (h : ∀ y, L / 8 < ‖y‖ → ‖y‖ < L / 2 → f y = 0) :
    newtonErrorOp L f x = 0 := by
  rw [collar_congr (g := 0) hx h]
  simp [newtonErrorOp]

end

/-- A collar estimate, using support of the error kernel in the
appropriate annulus. -/
lemma collar_error {f : R3 → R3} (hf : Continuous f)
    {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hc : ∀ y, L / 10 ≤ ‖y‖ → ‖y‖ ≤ L / 2 → ‖f y‖ ≤ ε)
    {x} (hx : ‖x‖ ≤ L / 10) :
    ‖newtonErrorOp L f x‖ ≤ newtonC * ε := by
  refine (newtonErrorOp_annulus hf hL x 0 hε.le (fun y hy => ?_)).norm_le
  have lt : L / 10 < L / 8 := by linarith only [hL]
  obtain ⟨hl, hu⟩ := collar_annulus (hx.trans_lt lt) hy
  exact hc _ (lt.trans hl).le hu.le

/-- Interior div-curl estimate. `r` is a free kernel split scale. -/
theorem curl_field_bound {v : R3 → R3} (hv : ContDiff ℝ 1 v) (hd : coordDivergence v = 0)
    {R r A B C : ℝ} {x} (hr : 0 < r) (hR : r ≤ R)
    (ha : ∀ y ∈ closedBall x R, ‖v y‖ ≤ A)
    (hb : ∀ y ∈ closedBall x R, ‖curl v y‖ ≤ B)
    (hc : ∀ y ∈ closedBall x r, dist (curl v x) (curl v y) ≤ C * dist x y) :
    ‖fderiv ℝ v x‖ ≤ singularC 3 newtonC * ((1 + Real.log (R / r)) * B + r * C)
      + newtonC * A / (R / newtonC) := by
  have hp := hr.trans_le hR
  have h₀ : Continuous (curl v) := (contDiff_curl hv (k := 0) (by decide)).continuous
  have hs : SeesAtMost R R (curl v) x := .self hp
  have hb' := (bsKernel_bound.log_bound h₀ hs hr hR hb zero_lt_one
    (B := C) (by simpa using hc)).2
  rw [← biotSavart_eq_conv, biotSavart_curl_pos hv hd hp,
    fderiv_sub (hv.differentiable one_ne_zero _)
      ((smooth_newtonErrorOp hv.continuous _).differentiable (by simp) _),
    Real.rpow_one, div_one] at hb'
  refine (norm_le_norm_sub_add _ _).trans (add_le_add hb' ?_)
  exact (newtonErrorOp_jetNorm hv.continuous hp x 1 (fun _ hy =>
    ha _ (closedBall_subset_closedBall (by linarith) hy))).fderiv_le
      (div_pos hp newtonC_pos) le_rfl

end

/-!
## Near and far split

For the layer proof we usually estimate velocity induced by a curl.
The jet estimate on the outer field uses only the size of the impulse
before taking curl.
-/

namespace TailBS

/-- Absolute estimate constant. -/
def C : ℝ := max (4 * newtonC) (6 * newtonC * shellC 3)

variable [KernelTheory] {𝕜 : Type} [RCLike 𝕜]
variable {r L : ℝ} {x : R3} {f : R3 → V 3 𝕜} {A : ℝ}

theorem one_le : 1 ≤ C :=
  le_trans (by linarith only [newtonKernel_bound.one_le]) (le_max_left ..)

private lemma budget (a : ℝ) (ha : a ≤ 6) : a * newtonC * shellC 3 ≤ C :=
  le_max_of_le_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha newtonC_pos.le) shellC_pos.le)

theorem tail_eq (hr : 0 < r) (hL : 0 < L) (hf : ContDiff ℝ 1 f) :
    biotSavart L (curl f) - biotSavart r (curl f) = kconv (kernelTail lerayKernel L r) f := by
  rw [biotSavart_tail_curl hf (.inl hL) hr, add_sub_cancel_left]

theorem jetNorm (hr : 0 < r) (hrL : r ≤ L) (hf : ContDiff ℝ 1 f)
    (ha : ∀ y ∈ closedBall x L, ‖f y‖ ≤ A) (k) :
    JetBoundAt k 2 (r / C) (biotSavart L (curl f) - biotSavart r (curl f)) x
      (C * (1 + Real.log (L / r)) * A) := by
  have hL := hr.trans_le hrL
  rw [tail_eq hr hL hf]
  have j := lerayKernel_bound.jetNorm_tail_zero hf.continuous (.self hL) hr hrL (.inr hrL) ha k
  have hA := (norm_nonneg _).trans (ha x (mem_closedBall_self hL.le))
  exact (j.shrink (div_le_div_of_nonneg_left hr.le
    (mul_pos (by norm_num) newtonC_pos) (le_max_left ..))).weaken
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
      (add_nonneg zero_le_one (Real.log_nonneg ((one_le_div hr).mpr hrL)))) hA)

theorem near_le (hL : 0 < L) (ha : ∀ y ∈ closedBall x L, ‖f y‖ ≤ A) :
    ‖biotSavart L f x‖ ≤ C * L * A := by
  have hA := (norm_nonneg _).trans (ha x (mem_closedBall_self hL.le))
  apply (norm_biotSavart_local hL ha).trans
  gcongr
  rw [mul_comm]
  simpa using budget 1 (by norm_num)

theorem near_C1 (hL : 0 < L) (hf : ContDiff ℝ 1 f)
    (ha : ∀ y ∈ closedBall x L, ‖f y‖ ≤ A ∧ ‖fderiv ℝ f y‖ ≤ A) :
    ‖biotSavart L f x‖ ≤ C * L * A ∧ ‖fderiv ℝ (biotSavart L f) x‖ ≤ C * L * A := by
  have hA := (norm_nonneg _).trans (ha x (mem_closedBall_self hL.le)).1
  have hf' : ContDiff ℝ (1 : ℕ) f := by simpa using hf
  have hj : JetBoundOn 1 1 1 f (closedBall x L) (2 * A) := by
    intro y hy
    refine ⟨hf'.contDiffAt, ?_⟩
    rw [jetNorm_one, max_eq_right zero_le_one, one_mul, two_mul]
    exact add_le_add (ha y hy).1 (ha y hy).2
  have hb := jetNorm_biotSavart_seen hf' hL (.self hL) hj
  rw [show shellC 3 * newtonC * L * (2 * A) = 2 * newtonC * shellC 3 * L * A by ring] at hb
  have hj' := hb.weaken (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (budget _ (by norm_num)) hL.le) hA)
  exact ⟨hj'.norm_le, by simpa using hj'.fderiv_le zero_lt_one le_rfl⟩

end TailBS

/-!
## Compact impulses and a directional derivative estimate

See Paper I, "A localized potential and a directional derivative". We give a
version of the commutator argument that allows estimating a single directional
derivative, using a C¹ direction field, without paying for its
Lipschitz constant between arbitrary points. We also record the variant in
which a gradient is discarded following Cartan's formula.

Assume `[ImpulseTheory]` (extends `KernelTheory`).

Entry points:

* `exists_impulse`: compact impulse with size and log derivative bounds.
* `biotSavart_curl_value` and `biotSavart_curl_direction`: estimates at a point.
* `fderiv_biotSavart_tail_cross`, `fderiv_tail_cartan`: exact formulas.
-/

section
variable {𝕜 : Type} [RCLike 𝕜]

/-- The integrand in a directional derivative formula. For a source `m`,
`a` will be the derivative along `Y` (or a replacement modulo gradients). -/
def lerayComm (K : R3 → V 3 𝕜 →L[ℝ] V 3 𝕜)
    (m a : R3 → V 3 𝕜) (Y : R3 → R3) (x v y : R3) : V 3 𝕜 :=
  K (x - y) (a y + coordDivergence Y y • m y) + fderiv ℝ K (x - y) (v - Y y) (m y)

/-- `D_Y m - grad (m ⋅ Y)`, using only curl and no other derivatives of m. -/
def cartanTerm (m : R3 → V 3 𝕜) (Y : R3 → R3) (y : R3) : V 3 𝕜 :=
  cross (curl m y) (ofRealVec 𝕜 (Y y)) -
    (WithLp.toLp 2 fun i => dot (m y) (ofRealVec 𝕜 (partialDeriv i Y y)))

/-- Properties of the compact impulse `m` supplied by `exists_impulse`.
For higher derivative estimates one can use `jetNorm_correction`: the difference
from the truncated induced velocity is smooth on an appropriate scale. -/
structure IsImpulse (C : ℝ) (c : R3) (b : ℝ) (f m : R3 → V 3 𝕜) (A : ℝ) : Prop where
  support : tsupport m ⊆ closedBall c (2 * b)
  smooth : ContDiff ℝ 1 m
  curl_eq : curl m = f
  bound (x) : ‖m x‖ ≤ C * b * A
  log_bound {r} (hr : 0 < r) (hb : r ≤ b)
      {B} (hB : ∀ x, ‖fderiv ℝ f x‖ ≤ B) (x) :
    ‖fderiv ℝ m x‖ ≤ C * ((1 + Real.log (b / r)) * A + r * B)
  jetNorm_correction (k) :
    JetBoundOn k 2 (b / C) (m - biotSavart b f) univ (C * b * A)

end

def directionC : ℝ := singularC 3 newtonC

/-- Conclusion of the compact impulse lemma at cost `C`. -/
def HasImpulse (C : ℝ) : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {c : R3} {b}, 0 < b →
    ∀ {f : R3 → V 3 𝕜}, ContDiff ℝ 1 f → coordDivergence f = 0 →
      Function.support f ⊆ closedBall c b →
      ∀ {A}, (∀ x, ‖f x‖ ≤ A) → ∃ m, IsImpulse C c b f m A

def impulseC : ℝ := Classical.epsilon (fun C => 0 < C ∧ HasImpulse C)

class ImpulseTheory : Prop extends KernelTheory where
  impulseC_pos : 0 < impulseC
  directionC_pos : 0 < directionC
  exists_impulse : HasImpulse impulseC
  fderiv_biotSavart_tail_cross {𝕜 : Type} [RCLike 𝕜]
      {w : R3 → V 3 𝕜} (hw : ContDiff ℝ 1 w) (hd : coordDivergence w = 0)
      {L} (hc : 0 < L ∨ HasCompactSupport w)
      {r} (hr : 0 < r) (x v) :
    fderiv ℝ (biotSavart L w - biotSavart r w) x v =
      kconv (kernelTail lerayKernel L r) (fun y => cross (w y) (ofRealVec 𝕜 v)) x
  fderiv_tail_cartan {𝕜 : Type} [RCLike 𝕜]
      {m : R3 → V 3 𝕜} (hm : ContDiff ℝ 1 m)
      {Y : R3 → R3} (hY : ContDiff ℝ 1 Y)
      {L} (hc : 0 < L ∨ HasCompactSupport m)
      {r} (hr : 0 < r) (x v) :
    let K := kernelTail (lerayKernel (𝕜 := 𝕜)) L r
    let F := lerayComm K m (cartanTerm m Y) Y x v
    Integrable F ∧ fderiv ℝ (kconv K m) x v = ∫ y, F y
  biotSavart_curl_value {𝕜 : Type} [RCLike 𝕜] {m : R3 → V 3 𝕜} (hm : ContDiff ℝ 1 m)
      {L D r} {x} (hsees : SeesAtMost L D m x)
      (hr : 0 < r) (hD : r ≤ D)
      {M} (hM : ∀ y ∈ closedBall x D, ‖m y‖ ≤ M)
      {W} (hW : ∀ y ∈ closedBall x r, ‖curl m y‖ ≤ W) :
    ‖biotSavart L (curl m) x‖ ≤ directionC * ((1 + Real.log (D / r)) * M + r * W)
  /-- Directional derivative estimate for velocity induced by the curl
  of an impulse `m`. The direction field `Y` on the source does not have
  to be Lipschitz globally; what matters is comparing it to the observation
  direction. The last hypothesis `hN` allows either estimating `D_Y m`
  directly or using Cartan. -/
  biotSavart_curl_direction {𝕜 : Type} [RCLike 𝕜] {m : R3 → V 3 𝕜}
      (hm : ContDiff ℝ 1 m) (hw : ContDiff ℝ 1 (curl m))
      {Y : R3 → R3} (hY : ContDiff ℝ 1 Y)
      {L D r} {x} (hsees : SeesAtMost L D m x)
      (hr : 0 < r) (hD : r ≤ D)
      {M} (hM : ∀ y ∈ closedBall x D, ‖m y‖ ≤ M)
      {v W} (hW : ∀ y ∈ closedBall x r, ‖fderiv ℝ (curl m) y v‖ ≤ W)
      {A N : ℝ} (hA0 : 0 ≤ A) (hN0 : 0 ≤ N)
      (hA : ∀ y ∈ closedBall x D ∩ tsupport m,
        ‖v - Y y‖ ≤ A * dist x y ∧ |coordDivergence Y y| ≤ A)
      (hN : (∀ y ∈ closedBall x D ∩ tsupport m, ‖fderiv ℝ m y (Y y)‖ ≤ N) ∨
        ∀ y ∈ closedBall x D ∩ tsupport m, ‖cartanTerm m Y y‖ ≤ N) :
    ‖fderiv ℝ (biotSavart L (curl m)) x v‖ ≤
      directionC * ((1 + Real.log (D / r)) * (A * M + N) + r * W)

export ImpulseTheory (impulseC_pos directionC_pos exists_impulse fderiv_biotSavart_tail_cross
  fderiv_tail_cartan biotSavart_curl_value biotSavart_curl_direction)

end BiotSavart

end

end OAI.Analysis.PotentialTheory
