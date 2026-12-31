module

public import OAI.Analysis.Fourier.WeightedSobolev.Heat
public import OAI.Analysis.VectorCalculus.DifferentialOperators

/-!
# The Leray projection, vector operators and the Oseen multiplier

Hartley symbols. The first-order operators are odd: at frequency `ξ`
apply the matrix at `ξ` to the input at `-ξ`. The Leray and pressure
multipliers are even; they act without frequency reflection. We write
`P` for `leraySymbol` and `X ξ` for the image of `ξ` under scalar extension.

The differential operators were defined via sums of partials; see
`HasHartleyTransform.pdSum` (symbol) and `pdSum_apply` (pointwise evaluation).
Then most of the operator identities here reduce immediately to
pointwise computations in frequency space via the `HasHartleyTransform` API.
-/

open OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Fourier

@[expose] public noncomputable section
open _root_.MeasureTheory Filter
open scoped Real RealInnerProductSpace Topology

namespace WeightedSobolev
open scoped FastNormed FastVector FastLp FastSob

variable (𝕜 : Type) [RCLike 𝕜]

/-- Odd symbol for the gradient. -/
def gradSymbol (ξ : R3) : 𝕜 →L[𝕜] V 3 𝕜 :=
  (-(2 * π)) • (ContinuousLinearMap.id 𝕜 _).smulRight (ofRealVec 𝕜 ξ)

/-- Odd symbol for curl. -/
def curlSymbol (ξ : R3) : V 3 𝕜 →L[𝕜] V 3 𝕜 :=
  (-(2 * π)) • crossCLM 𝕜 (ofRealVec 𝕜 ξ)

/-- Odd symbol for matrix divergence. -/
def matDivSymbol (ξ : R3) : Mat 3 3 𝕜 →L[𝕜] V 3 𝕜 :=
  (-(2 * π)) • ContinuousLinearMap.apply 𝕜 (V 3 𝕜) (ofRealVec 𝕜 ξ)

/-- Odd symbol for the Oseen multiplier (positive sign: heat × Leray × divergence). -/
def stokesSymbol (t : ℝ) (ξ : R3) : Mat 3 3 𝕜 →L[𝕜] V 3 𝕜 :=
  heatSymbol t ξ • (leraySymbol 𝕜 ξ).comp (matDivSymbol 𝕜 ξ)

theorem stokesSymbol_apply (t : ℝ) (ξ : R3) (A : Mat 3 3 𝕜) :
    stokesSymbol 𝕜 t ξ A =
      heatSymbol t ξ • leraySymbol 𝕜 ξ ((-(2 * π)) • A (ofRealVec 𝕜 ξ)) := rfl

namespace HartleySpace

variable {𝕜} {v w : Weight}

local notation "P" => leraySymbol 𝕜
local notation "X" => ofRealVec 𝕜

section

/-!
## Leray projection

The symbol projects off the frequency vector.
-/

section
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Helper for zero-order matrix multipliers of norm ≤ 1. -/
theorem HasHartleyTransform.orderZero {f : HartleySpace w E} {φ} (hf : HasHartleyTransform f φ)
    (m : R3 → E →L[ℝ] F)
    (hc : ∀ ξ, ξ ≠ 0 → ∀ u, ContinuousAt (fun x => m x u) ξ)
    (h : ∀ ξ u, ‖m ξ u‖ ≤ ‖u‖) :
    HasHartleyTransform (HartleySpace.multiplier w m f) (fun ξ => m ξ (φ ξ)) := by
  refine hf.multiplier ?_ (C := 1) (Eventually.of_forall fun ξ => ?_)
  · have hc' : ContinuousOn m {0}ᶜ := fun _ hx =>
      (continuousAt_clm_apply.mpr (hc _ hx)).continuousWithinAt
    rw [← Measure.restrict_eq_self_of_ae_mem (s := {0}ᶜ) ae_ne_zero]
    have := secondCountableTopologyEither_of_left R3 (E →L[ℝ] F)
    exact hc'.aestronglyMeasurable (measurableSet_singleton _).compl
  · rw [one_mul]
    refine mul_le_of_le_one_right (w.pos ξ).le
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_)
    exact (h ξ u).trans_eq (one_mul _).symm

end

namespace Leray

open scoped InnerProductSpace
open Submodule

theorem inner_X (ξ : R3) (u : V 3 𝕜) : inner 𝕜 (X ξ) u = dot (X ξ) u := by
  rw [← dot_conj_left, conjVec_ofRealVec]

variable (𝕜) in
theorem projection (ξ : R3) : P ξ = (𝕜 ∙ X ξ)ᗮ.starProjection := by
  refine ContinuousLinearMap.ext fun u => ?_
  rw [leraySymbol_apply, starProjection_orthogonal_val, starProjection_singleton,
    norm_ofRealVec, RCLike.ofReal_pow, inner_X, div_eq_inv_mul, smul_smul]

variable (𝕜) in
theorem kills (ξ : R3) : P ξ (X ξ) = 0 := by
  rw [projection, starProjection_orthogonalComplement_singleton_eq_zero]

theorem sq (ξ : R3) (u : V 3 𝕜) :
    (‖ξ‖ ^ 2) • (u - P ξ u) = dot (X ξ) u • X ξ := by
  rw [projection, starProjection_orthogonal_val, sub_sub_cancel,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), ← norm_ofRealVec (𝕜 := 𝕜) ξ,
    smul_starProjection_singleton, inner_X]

variable (𝕜) in
theorem scale {r : ℝ} (hr : r ≠ 0) (ξ : R3) : P (r • ξ) = P ξ := by
  rw [projection, projection]
  have e : 𝕜 ∙ X (r • ξ) = 𝕜 ∙ X ξ := by
    rw [map_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact span_singleton_smul_eq (by simpa using hr) _
  congr

variable (𝕜) in
theorem neg (ξ : R3) : P (-ξ) = P ξ := by
  simpa only [neg_one_smul] using scale 𝕜 (r := -1) (by simp) ξ

variable (𝕜) in
theorem factor_cont {ξ : R3} (h : ξ ≠ 0) :
    ContinuousAt (fun x : R3 => ((↑‖x‖ : 𝕜) ^ 2)⁻¹) ξ :=
  (ContinuousAt.inv₀ (by fun_prop) (by simp [h]))

theorem cont {ξ : R3} (h : ξ ≠ 0) (u : V 3 𝕜) :
    ContinuousAt (fun x => P x u) ξ := by
  simp only [leraySymbol_apply, ← inner_X]
  have cx : ContinuousAt X ξ := (X).continuous.continuousAt
  have cd : ContinuousAt (fun x => inner 𝕜 (X x) u) ξ := cx.inner continuousAt_const
  exact continuousAt_const.sub ((factor_cont 𝕜 h).smul (cd.smul cx))

theorem le_apply (ξ : R3) (u : V 3 𝕜) : ‖P ξ u‖ ≤ ‖u‖ := by
  rw [projection]
  exact norm_starProjection_apply_le _ _

end Leray

open Leray Submodule

theorem HasHartleyTransform.leray {f : HartleySpace w (V 3 𝕜)} {φ} (hf : HasHartleyTransform f φ) :
    HasHartleyTransform (leray f) (fun ξ => P ξ (φ ξ)) :=
  hf.orderZero (fun ξ => (P ξ).restrictScalars ℝ) (fun _ h => Leray.cont h) le_apply

theorem inner_leray (f g : HartleySpace w (V 3 𝕜)) :
    inner 𝕜 (leray f) g = inner 𝕜 f (leray g) := by
  rw [f.hasHart.leray.inner' 𝕜 g.hasHart, f.hasHart.inner' 𝕜 g.hasHart.leray]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [projection, inner_starProjection_left_eq_right]

/-- Real inner product even when it's not *definitionally* the
real part of the complex one. -/
theorem re_eq (𝕜 : Type) [RCLike 𝕜] {G : Type} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [InnerProductSpace 𝕜 G] (x y : G) :
    inner ℝ x y = RCLike.re (inner 𝕜 x y) := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]

theorem inner_leray_real (f g : HartleySpace w (V 3 𝕜)) :
    ⟪leray f, g⟫ = ⟪f, leray g⟫ := by
  rw [re_eq 𝕜, re_eq 𝕜 f (leray g), inner_leray]

theorem leray_smul (c : 𝕜) (f : HartleySpace w (V 3 𝕜)) :
    leray (c • f) = c • leray f :=
  (f.hasHart.smul c).leray.eq (f.hasHart.leray.smul c) fun _ => map_smul ..

theorem norm_leray_le (f : HartleySpace w (V 3 𝕜)) : ‖leray f‖ ≤ ‖f‖ := by
  refine (f.hasHart.leray.norm_le f.hasHart ?_).trans_eq (one_mul _)
  intro ξ
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (le_apply ..) (Weight.pos _ ξ).le

theorem leray_leray (f : HartleySpace w (V 3 𝕜)) : leray (leray f) = leray f :=
  f.hasHart.leray.leray.eq f.hasHart.leray fun ξ => by
    rw [projection]
    exact starProjection_eq_self_iff.mpr (starProjection_apply_mem ..)

end

section

/-!
## Vector differential operators

A constant-coefficient first-order operator has the prescribed symbol
by summing partial derivatives; no measurability or growth arguments
are required here. Algebraic identities include the Helmholtz decomposition
after applying the Laplacian (to avoid a singularity at zero).
-/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] {A : Fin 3 → E →L[𝕜] F}

theorem HasHartleyTransform.pdSum {f : HartleySpace w E}
    {φ} (hf : HasHartleyTransform f φ) (h : v.up 1 ≤ w)
    (A : Fin 3 → E →L[𝕜] F) :
    HasHartleyTransform (HartleySpace.pdSum v A f)
      (fun ξ => (-(2 * π)) • diffSym A (ofRealVec 𝕜 ξ) (φ (-ξ))) := by
  rw [HartleySpace.pdSum, _root_.sum_apply]
  refine (HasHartleyTransform.sum
    (fun i _ => (hf.partialDeriv h i).map ((A i).restrictScalars ℝ))).congr fun ξ => ?_
  rw [diffSym_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, mul_smul, ofRealVec_apply, ← RCLike.real_smul_eq_coe_smul]
  rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem pdSum_apply {D} (hd : IsDiffOp D A)
    (h : v.up 1 ≤ w) {f : HartleySpace w E} (hf : ContDiff ℝ 1 f) (x : R3) :
    pdSum v A f x = D f x := by
  rw [pdSum, _root_.sum_apply]
  refine congrFun (HasRepresentative.coe_eq ?_
    (contDiff_diffOp (hf := hf) hd (m := 0) (by simp)).continuous) x
  exact (HasRepresentative.sum
    (fun i _ => (f.hasPhys.partialDeriv h i hf).map ((A i).restrictScalars ℝ))).congr
    (fun x => (hd.apply _ x).symm)

end

namespace Vector

theorem grad_eq (ξ) (c) :
    gradSymbol 𝕜 ξ c = (-(2 * π)) • (c • X ξ) := rfl

theorem curl_eq (ξ) (u) :
    curlSymbol 𝕜 ξ u = (-(2 * π)) • cross (X ξ) u := rfl

theorem mat_eq (ξ) (A : Mat 3 3 𝕜) :
    matDivSymbol 𝕜 ξ A = (-(2 * π)) • A (X ξ) := rfl

theorem norm_mat (ξ) (A : Mat 3 3 𝕜) :
    ‖matDivSymbol 𝕜 ξ A‖ ≤ angularFrequency ξ * ‖A‖ := by
  have hp : 0 ≤ 2 * π := by positivity
  rw [mat_eq, norm_smul, norm_neg, Real.norm_of_nonneg hp, angularFrequency, mul_assoc _ ‖ξ‖]
  exact mul_le_mul_of_nonneg_left
    ((A.le_opNorm (X ξ)).trans_eq (by rw [norm_ofRealVec, mul_comm])) hp

end Vector

open HartleySpace.Vector

theorem HasHartleyTransform.grad {f : HartleySpace w 𝕜}
    {φ} (hf : HasHartleyTransform f φ) (h : v.up 1 ≤ w) :
    HasHartleyTransform (HartleySpace.grad v f) (fun ξ => gradSymbol 𝕜 ξ (φ (-ξ))) :=
  (hf.pdSum h gradCoeff).congr fun _ => by rw [grad_eq, gradSym]

theorem HasHartleyTransform.curl {f : HartleySpace w (V 3 𝕜)}
    {φ} (hf : HasHartleyTransform f φ) (h : v.up 1 ≤ w) :
    HasHartleyTransform (HartleySpace.curl v f) (fun ξ => curlSymbol 𝕜 ξ (φ (-ξ))) :=
  (hf.pdSum h curlCoeff).congr fun _ => by rw [curl_eq, curlSym]

theorem HasHartleyTransform.matrixDivergence {f : HartleySpace w (Mat 3 3 𝕜)}
    {φ} (hf : HasHartleyTransform f φ) (h : v.up 1 ≤ w) :
    HasHartleyTransform (HartleySpace.matrixDivergence v f) (fun ξ => matDivSymbol 𝕜 ξ (φ (-ξ))) :=
  (hf.pdSum h matDivCoeff).congr fun _ => by rw [mat_eq, matDivSym]

theorem grad_apply (h : v.up 1 ≤ w) {f : HartleySpace w 𝕜}
    (hf : ContDiff ℝ 1 f) (x : R3) : HartleySpace.grad v f x = VectorCalculus.grad f x :=
  pdSum_apply grad_op h hf x

theorem curl_apply (h : v.up 1 ≤ w) {f : HartleySpace w (V 3 𝕜)}
    (hf : ContDiff ℝ 1 f) (x : R3) : HartleySpace.curl v f x = VectorCalculus.curl f x :=
  pdSum_apply curl_op h hf x

theorem matrixDivergence_apply (h : v.up 1 ≤ w) {f : HartleySpace w (Mat 3 3 𝕜)}
    (hf : ContDiff ℝ 1 f) (x : R3) : HartleySpace.matrixDivergence v f x =
      VectorCalculus.matrixDivergence f x :=
  pdSum_apply matrixDivergence_op h hf x

namespace Vector

theorem proj_grad (ξ) (c) : P ξ (gradSymbol 𝕜 ξ c) = 0 := by
  rw [grad_eq, ContinuousLinearMap.map_smul_of_tower, map_smul, Leray.kills,
    smul_zero, smul_zero]

theorem proj_curl (ξ) (u) : P ξ (curlSymbol 𝕜 ξ u) = curlSymbol 𝕜 ξ u := by
  have ho : dot (X ξ) (cross (X ξ) u) = 0 := by
    rw [dot_cross, dot_cross, cross_self_eq_zero, dot_zero_right]
  rw [curl_eq, ContinuousLinearMap.map_smul_of_tower, leraySymbol_apply,
    ho, zero_smul, smul_zero, sub_zero]

theorem curl_proj (ξ) (u) : curlSymbol 𝕜 ξ (P (-ξ) u) = curlSymbol 𝕜 ξ u := by
  rw [Leray.neg, leraySymbol_apply, map_sub, map_smul, map_smul, curl_eq _ (X ξ)]
  simp only [cross_self_eq_zero, smul_zero, sub_zero]

theorem cross_sq (ξ) (u) :
    cross (X ξ) (cross (X (-ξ)) u) = ‖ξ‖ ^ 2 • P ξ u := by
  rw [map_neg, cross_neg_left, cross_neg_right, cross_skew, neg_neg,
    cross_cross_left, dot_comm u, ← Leray.sq, dot_ofRealVec, dot_self,
    ← RCLike.real_smul_eq_coe_smul, smul_sub, sub_sub_cancel]

theorem factor_sq (ξ) : (-(2 * π)) ^ 2 * ‖ξ‖ ^ 2 = angularFrequency ξ ^ 2 := by
  rw [neg_sq, angularFrequency, ← mul_pow]

theorem curl_curl (ξ) (u) :
    curlSymbol 𝕜 ξ (curlSymbol 𝕜 (-ξ) u) = angularFrequency ξ ^ 2 • P ξ u := by
  rw [curl_eq (-ξ), ContinuousLinearMap.map_smul_of_tower, curl_eq, cross_sq,
    smul_smul, smul_smul, ← sq, factor_sq]

theorem grad_div (ξ) (u) :
    gradSymbol 𝕜 ξ ((-(2 * π)) • dot (X (-ξ)) u) = (-(angularFrequency ξ ^ 2)) • (u - P ξ u) := by
  rw [ContinuousLinearMap.map_smul_of_tower, map_neg, dot_neg_left,
    map_neg, smul_neg, grad_eq, ← Leray.sq, smul_smul, smul_smul, ← sq,
    factor_sq, neg_smul]

end Vector

theorem leray_grad (h : v.up 1 ≤ w) (f : HartleySpace w 𝕜) : leray (HartleySpace.grad v f) = 0 :=
  (f.hasHart.grad h).leray.eq HasHartleyTransform.zero fun _ => proj_grad ..

theorem leray_curl (h : v.up 1 ≤ w) (f : HartleySpace w (V 3 𝕜)) :
    leray (HartleySpace.curl v f) = HartleySpace.curl v f :=
  (f.hasHart.curl h).leray.eq (f.hasHart.curl h) fun _ => proj_curl ..

theorem curl_leray (h : v.up 1 ≤ w) (f : HartleySpace w (V 3 𝕜)) :
    HartleySpace.curl v (leray f) = HartleySpace.curl v f :=
  (f.hasHart.leray.curl h).eq (f.hasHart.curl h) fun ξ => curl_proj ξ _

theorem curl_eq_zero_iff (h : v.up 1 ≤ w) (f : HartleySpace w (V 3 𝕜)) :
    HartleySpace.curl v f = 0 ↔ leray f = 0 := by
  refine ⟨fun e => ?_, fun e => by rw [← curl_leray h, e, map_zero]⟩
  apply f.hasHart.leray.eq_ae HasHartleyTransform.zero
  have z := f.hasHart.curl h
  rw [e] at z
  filter_upwards [z.ae_neg, (HasHartleyTransform.zero (w := v)
    (E := V 3 𝕜)).ae_neg, ae_ne_zero] with ξ ec ez hξ
  have hn : angularFrequency ξ ^ 2 ≠ 0 := by unfold angularFrequency; positivity
  apply (smul_eq_zero_iff_right hn).mp
  rw [neg_neg] at ec
  rw [← curl_curl, ← ec, ez, map_zero]

/-- Laplacian is a gradient modulo the solenoidal part
(use divergence for `g`). -/
theorem coordLaplacian_gradient (f : HartleySpace (w.up 2) (V 3 𝕜)) :
    ∃ g : HartleySpace (w.up 1) 𝕜, HartleySpace.coordLaplacian w f - leray
      (HartleySpace.coordLaplacian w f) = HartleySpace.grad w g := by
  have h : (w.up 1).up 1 ≤ w.up 2 := le_rfl
  have hg := f.hasHart.pdSum h divgCoeff
  have hy := f.hasHart.coordLaplacian le_rfl
  refine ⟨_, (hy.sub hy.leray).eq (hg.grad le_rfl) ?_⟩
  intro ξ
  rw [neg_neg, divgSym, Vector.grad_div, ContinuousLinearMap.map_smul_of_tower, ← smul_sub]
  rfl

theorem curl_twice (f : HartleySpace (w.up 2) (V 3 𝕜)) :
    HartleySpace.curl w (HartleySpace.curl (w.up 1) f) =
      -leray (HartleySpace.coordLaplacian w f) := by
  have h : (w.up 1).up 1 ≤ w.up 2 := le_rfl
  refine ((f.hasHart.curl h).curl le_rfl).eq (f.hasHart.coordLaplacian le_rfl).leray.neg ?_
  intro ξ
  rw [neg_neg, Vector.curl_curl, ContinuousLinearMap.map_smul_of_tower, neg_smul, neg_neg]
  rfl

/-! ## Pressure -/

namespace Pressure

theorem eq (ξ) (A : Mat 3 3 𝕜) :
    pressureSymbol 𝕜 ξ A = (-((↑‖ξ‖ : 𝕜) ^ 2)⁻¹) * dot (X ξ) (A (X ξ)) := rfl

theorem norm_le (ξ) (A : Mat 3 3 𝕜) : ‖pressureSymbol 𝕜 ξ A‖ ≤ ‖A‖ := by
  have h : ‖dot (X ξ) (A (X ξ))‖ ≤ ‖ξ‖ ^ 2 * ‖A‖ := by
    refine ((norm_dot_le ..).trans
      (mul_le_mul_of_nonneg_left (A.le_opNorm (X ξ)) (norm_nonneg (X ξ)))).trans_eq ?_
    rw [norm_ofRealVec, sq, mul_assoc, mul_comm ‖A‖]
  rw [eq, norm_mul, norm_neg, norm_inv, norm_pow, RCLike.norm_ofReal, abs_norm]
  by_cases hz : ξ = 0
  · simp [hz]
  exact (inv_mul_le_iff₀ (by positivity)).mpr h

theorem cont {ξ : R3} (h : ξ ≠ 0) (A : Mat 3 3 𝕜) :
    ContinuousAt (fun x => pressureSymbol 𝕜 x A) ξ := by
  simp only [eq, ← Leray.inner_X]
  have cx : ContinuousAt X ξ := (X).continuous.continuousAt
  exact (Leray.factor_cont 𝕜 h).neg.mul (cx.inner (A.continuous.continuousAt.comp cx))

theorem gradient (ξ) (A : Mat 3 3 𝕜) :
    leraySymbol 𝕜 ξ (matDivSymbol 𝕜 ξ A) =
      matDivSymbol 𝕜 ξ A + gradSymbol 𝕜 ξ (pressureSymbol 𝕜 (-ξ) A) := by
  rw [Vector.mat_eq, ContinuousLinearMap.map_smul_of_tower, leraySymbol_apply,
    Vector.grad_eq, eq, map_neg, map_neg, dot_neg_left, dot_neg_right, neg_neg, norm_neg,
    ← smul_add, neg_mul, neg_smul _ (X ξ), ← sub_eq_add_neg, mul_smul]

end Pressure

theorem HasHartleyTransform.pressure {f : HartleySpace w (Mat 3 3 𝕜)}
    {φ} (hf : HasHartleyTransform f φ) :
    HasHartleyTransform (pressure f) (fun ξ => pressureSymbol 𝕜 ξ (φ ξ)) :=
  hf.orderZero (fun ξ => (pressureSymbol 𝕜 ξ).restrictScalars ℝ)
    (fun _ h => Pressure.cont h) Pressure.norm_le

/-- Projected matrix divergence splits into a local term plus a pressure gradient. -/
theorem leray_matrixDivergence (h : v.up 1 ≤ w) (f : HartleySpace w (Mat 3 3 𝕜)) :
    leray (HartleySpace.matrixDivergence v f) =
      HartleySpace.matrixDivergence v f + HartleySpace.grad v (pressure f) :=
  let hy := f.hasHart.matrixDivergence h
  hy.leray.eq (hy.add (f.hasHart.pressure.grad h)) fun _ => Pressure.gradient ..

theorem pressure_toWeight (h : v ≤ w) (f : HartleySpace w (Mat 3 3 𝕜)) :
    pressure (toWeight v f) = toWeight v (pressure f) :=
  (f.hasHart.toWeight h).pressure.eq (f.hasHart.pressure.toWeight h) fun _ => rfl

end

/-!
## Oseen multipliers and commutation with translations and scaling
-/

variable {s t : ℝ}

local notation "S" => stokesSymbol 𝕜

namespace Stokes

theorem eq (t ξ A) : S t ξ A =
    heatSymbol t ξ • leraySymbol 𝕜 ξ (matDivSymbol 𝕜 ξ A) := rfl

theorem bound (ht : 0 < t) (ξ A) :
    ‖S t ξ A‖ ≤ (Real.sqrt t)⁻¹ * ‖A‖ := by
  rw [eq, norm_smul, Real.norm_of_nonneg (Diffusion.nonneg ..)]
  refine (mul_le_mul_of_nonneg_left
    ((Leray.le_apply ..).trans (Vector.norm_mat ..)) (Diffusion.nonneg ..)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Diffusion.grad_bound ht ξ) (norm_nonneg _)

theorem add (s t ξ A) : S (s + t) ξ A = heatSymbol s ξ • S t ξ A := by
  rw [eq, eq, Diffusion.add, mul_smul]

end Stokes

variable (𝕜) in
theorem continuousOn_stokesTo (v w : Weight) :
    ContinuousOn (fun t => stokesTo (w := w) (𝕜 := 𝕜) v t) (Set.Ioi 0) :=
  continuousOn_const.clm_comp (continuousOn_heatTo _ _)

namespace HasHartleyTransform
variable {f : HartleySpace w (Mat 3 3 𝕜)} {φ : R3 → Mat 3 3 𝕜}

theorem stokesTo (hf : HasHartleyTransform f φ) (ht : 0 ≤ t) (h : t = 0 → v.up 1 ≤ w) :
    HasHartleyTransform (stokesTo v t f) (fun ξ => S t ξ (φ (-ξ))) :=
  ((hf.heatTo ht h).matrixDivergence le_rfl).leray.congr fun ξ => by
    rw [Stokes.eq, Diffusion.neg, ContinuousLinearMap.map_smul_of_tower,
      ContinuousLinearMap.map_smul_of_tower]

theorem stokes (hf : HasHartleyTransform f φ) (ht : 0 < t) :
    HasHartleyTransform (HartleySpace.stokes t f) (fun ξ => S t ξ (φ (-ξ))) :=
  hf.stokesTo ht.le (fun e => (ht.ne' e).elim)
end HasHartleyTransform

/-- Inverse-square-root smoothing bound, same weight on input and output. -/
theorem norm_stokes_le (ht : 0 < t) (f : HartleySpace w (Mat 3 3 𝕜)) :
    ‖HartleySpace.stokes t f‖ ≤ (Real.sqrt t)⁻¹ * ‖f‖ := by
  rw [← norm_reflect f]
  exact (f.hasHart.stokes ht).norm_le f.hasHart.reflect (fun ξ =>
    (mul_le_mul_of_nonneg_left (Stokes.bound ht ξ _) (w.pos ξ).le).trans_eq (mul_left_comm ..))

theorem stokesTo_smul (ht : 0 ≤ t) (h : t = 0 → v.up 1 ≤ w) (c : 𝕜) (f : HartleySpace w (Mat 3 3 𝕜)) :
    stokesTo v t (c • f) = c • stokesTo v t f :=
  ((f.hasHart.smul c).stokesTo ht h).eq ((f.hasHart.stokesTo ht h).smul c) fun _ => map_smul ..

theorem stokesTo_eq (v : Weight) (t : ℝ) (f : HartleySpace w (Mat 3 3 𝕜)) :
    stokesTo v t f = leray (HartleySpace.matrixDivergence v (heatTo (v.up 1) t f)) := rfl

theorem stokesTo_eq_heat (ht : 0 ≤ t) (h : v.up 1 ≤ w) (f : HartleySpace w (Mat 3 3 𝕜)) :
    stokesTo v t f = HartleySpace.heat t (leray (HartleySpace.matrixDivergence v f)) :=
  (f.hasHart.stokesTo ht (fun _ => h)).eq ((f.hasHart.matrixDivergence h).leray.heat ht)
    fun _ => Stokes.eq ..

theorem stokes_add (hs : 0 ≤ s) (ht : 0 < t) (f : HartleySpace w (Mat 3 3 𝕜)) :
    HartleySpace.stokes (s + t) f = HartleySpace.heat s (HartleySpace.stokes t f) :=
  (f.hasHart.stokes (add_pos_of_nonneg_of_pos hs ht)).eq
    ((f.hasHart.stokes ht).heat hs) fun _ => Stokes.add ..

/-! ### Symmetries and other compatibility lemmas -/

namespace Compat

theorem odd (t ξ A) : S t (-ξ) A = -S t ξ A := by
  rw [stokesSymbol_apply, stokesSymbol_apply, Diffusion.neg, Leray.neg, map_neg, map_neg,
    smul_neg, map_neg, smul_neg]

theorem translate (t a) (φ : R3 → Mat 3 3 𝕜) (ξ) :
    S t ξ (hartTranslate a φ (-ξ)) =
      hartTranslate a (fun ξ => S t ξ (φ (-ξ))) ξ := by
  rw [hartTranslate, hartTranslate, inner_neg_left, mul_neg, Real.cos_neg, Real.sin_neg,
    map_sub, ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower,
    odd, neg_smul, smul_neg]

theorem heat_scale (hs : 0 < s) (t ξ) :
    heatSymbol (t * s ^ 2) (s⁻¹ • ξ) = heatSymbol t ξ := by
  rw [← Diffusion.scale hs.le, smul_inv_smul₀ hs.ne']

theorem scale (hs : 0 < s) (t ξ A) :
    S (t * s ^ 2) (s⁻¹ • ξ) A = s⁻¹ • S t ξ A := by
  rw [stokesSymbol_apply, stokesSymbol_apply, heat_scale hs, Leray.scale _ (inv_ne_zero hs.ne'),
    map_smul (ofRealVec 𝕜), A.map_smul_of_tower, smul_comm (-(2 * π)) s⁻¹,
    ContinuousLinearMap.map_smul_of_tower, smul_comm]

end Compat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem leray_toWeight (h : v ≤ w) (f : HartleySpace w (V 3 𝕜)) :
    leray (toWeight v f) = toWeight v (leray f) :=
  (f.hasHart.toWeight h).leray.eq (f.hasHart.leray.toWeight h) fun _ => rfl

theorem leray_heatTo (ht : 0 ≤ t) (h : t = 0 → v ≤ w) (f : HartleySpace w (V 3 𝕜)) :
    leray (heatTo v t f) = heatTo v t (leray f) :=
  (f.hasHart.heatTo ht h).leray.eq (f.hasHart.leray.heatTo ht h)
    fun _ => ContinuousLinearMap.map_smul_of_tower ..

theorem heat_toWeight (h : v ≤ w) (ht : 0 ≤ t) (f : HartleySpace w E) :
    HartleySpace.heat t (toWeight v f) = toWeight v (HartleySpace.heat t f) :=
  ((f.hasHart.toWeight h).heat ht).eq ((f.hasHart.heat ht).toWeight h) fun _ => rfl

theorem stokes_toWeight (h : v ≤ w) (ht : 0 < t) (f : HartleySpace w (Mat 3 3 𝕜)) :
    HartleySpace.stokes t (toWeight v f) = toWeight v (HartleySpace.stokes t f) :=
  ((f.hasHart.toWeight h).stokes ht).eq ((f.hasHart.stokes ht).toWeight h) fun _ => rfl

variable [FiniteDimensional ℝ E]

theorem leray_translate (a : R3) (f : HartleySpace w (V 3 𝕜)) :
    leray (translate a f) = translate a (leray f) :=
  (f.hasHart.translate a).leray.eq (f.hasHart.leray.translate a) fun ξ => by
    rw [hartTranslate, hartTranslate, Leray.neg, map_sub,
      ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower]

theorem heat_translate (ht : 0 ≤ t) (a : R3) (f : HartleySpace w E) :
    HartleySpace.heat t (translate a f) = translate a (HartleySpace.heat t f) :=
  ((f.hasHart.translate a).heat ht).eq ((f.hasHart.heat ht).translate a) fun ξ => by
    rw [hartTranslate, hartTranslate, Diffusion.neg, smul_sub, smul_comm,
      smul_comm _ (Real.sin _)]

theorem stokes_translate (ht : 0 < t) (a : R3) (f : HartleySpace w (Mat 3 3 𝕜)) :
    HartleySpace.stokes t (translate a f) = translate a (HartleySpace.stokes t f) :=
  ((f.hasHart.translate a).stokes ht).eq ((f.hasHart.stokes ht).translate a)
    fun _ => Compat.translate ..

variable {k : ℕ}

theorem leray_dilate (hs : 0 < s) (f : Sobolev k (V 3 𝕜)) :
    leray (dilate s f) = dilate s (leray f) :=
  (f.hasHart.dilate hs).leray.eq (f.hasHart.leray.dilate hs) fun ξ => by
    rw [Leray.scale _ (inv_ne_zero hs.ne'), ContinuousLinearMap.map_smul_of_tower]

theorem heat_dilate (ht : 0 ≤ t) (hs : 0 < s) (f : Sobolev k E) :
    HartleySpace.heat t (dilate s f) = dilate s (HartleySpace.heat (t * s ^ 2) f) :=
  ((f.hasHart.dilate hs).heat ht).eq
    ((f.hasHart.heat (mul_nonneg ht (sq_nonneg _))).dilate hs) fun ξ => by
      rw [Compat.heat_scale hs, smul_comm]

theorem stokes_dilate (ht : 0 < t) (hs : 0 < s) (f : Sobolev k (Mat 3 3 𝕜)) :
    HartleySpace.stokes t (dilate s f) = s • dilate s (HartleySpace.stokes (t * s ^ 2) f) :=
  ((f.hasHart.dilate hs).stokes ht).eq
    (((f.hasHart.stokes (mul_pos ht (pow_pos hs 2))).dilate hs).smul s) fun ξ => by
      rw [smul_neg, Compat.scale hs, ContinuousLinearMap.map_smul_of_tower,
        smul_comm s, smul_inv_smul₀ hs.ne']

end HartleySpace
end WeightedSobolev

end

end OAI.Analysis.Fourier
