module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic

/-!
# Helpers for analyticity

Mostly over the reals and for operations involving continuous linear maps.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity

public section
noncomputable section
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed RealInnerProductSpace

namespace AnalyticAt

variable {E : Type*} [NormedAddCommGroup E] {x : E}

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
variable {f : E → F} {g : E → G}

lemma ngClm (hf : AnalyticAt 𝕜 f x) (L : F →L[𝕜] G) :
    AnalyticAt 𝕜 (fun y => L (f y)) x :=
  (L.analyticAt _).comp hf

lemma ngFst {p : E → F × G} (hp : AnalyticAt 𝕜 p x) :
    AnalyticAt 𝕜 (fun y => (p y).1) x :=
  AnalyticAt.ngClm hp (.fst ..)

lemma ngSnd {p : E → F × G} (hp : AnalyticAt 𝕜 p x) :
    AnalyticAt 𝕜 (fun y => (p y).2) x :=
  AnalyticAt.ngClm hp (.snd ..)

lemma ngBilinear (B : F →L[𝕜] G →L[𝕜] H)
    (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 g x) :
    AnalyticAt 𝕜 (fun y => B (f y) (g y)) x :=
  (B.analyticAt_bilinear _).comp (hf.prod hg)

lemma ngClmApply {a : E → F →L[𝕜] G}
    (ha : AnalyticAt 𝕜 a x) (hf : AnalyticAt 𝕜 f x) :
    AnalyticAt 𝕜 (fun y => a y (f y)) x :=
  ngBilinear (.id ..) ha hf

lemma ngClmComp {a : E → G →L[𝕜] H} {b : E → F →L[𝕜] G}
    (ha : AnalyticAt 𝕜 a x) (hb : AnalyticAt 𝕜 b x) :
    AnalyticAt 𝕜 (fun y => (a y).comp (b y)) x :=
  ngBilinear (.compL ..) ha hb

lemma ngDet [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    {p : E → F →L[𝕜] F} (hp : AnalyticAt 𝕜 p x) :
    AnalyticAt 𝕜 (fun y => (p y).det) x := by
  let b := Module.finBasis 𝕜 F
  simp only [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b,
    Matrix.det_apply', LinearMap.toMatrix_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul ?_
  refine Finset.analyticAt_fun_prod _ fun i _ => ?_
  exact AnalyticAt.ngClm (AnalyticAt.ngClmApply hp (analyticAt_const (v := b i)))
    (b.coord (σ i)).toContinuousLinearMap

end General

variable [NormedSpace ℝ E] {p : E → ℝ}

lemma ngSqrt (hp : AnalyticAt ℝ p x) (h : p x ≠ 0) :
    AnalyticAt ℝ (fun y => Real.sqrt (p y)) x :=
  (hp.contDiffAt.sqrt h).analyticAt

lemma ngAbs (hp : AnalyticAt ℝ p x) (h : p x ≠ 0) :
    AnalyticAt ℝ (fun y => |p y|) x := by
  simp only [← Real.sqrt_sq_eq_abs]
  exact AnalyticAt.ngSqrt (hp.pow _) (pow_ne_zero _ h)

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {f g : E → Y}

lemma ngInner (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => ⟪f y, g y⟫) x :=
  ngBilinear (innerSL ℝ) hf hg

lemma ngNormSq (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => ‖f y‖ ^ 2) x := by
  simp only [← real_inner_self_eq_norm_sq]
  exact AnalyticAt.ngInner hf hf

lemma ngNorm (hf : AnalyticAt ℝ f x) (h : f x ≠ 0) :
    AnalyticAt ℝ (fun y => ‖f y‖) x := by
  simpa only [Real.sqrt_sq (norm_nonneg _)] using
    (AnalyticAt.ngSqrt (AnalyticAt.ngNormSq hf)) (pow_ne_zero _ (norm_ne_zero_iff.mpr h))

end AnalyticAt

end

end

end OAI.MathematicalPhysics.NewtonianGravity
