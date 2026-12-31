module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import OAI.Analysis.NormEstimates.ScopedInstances
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.Determinant

/-! # Derivative tools

Mixed derivatives for maps on product spaces; determinant under composition.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis

public section
open Filter Function
open scoped Topology ContDiff

namespace VectorCalculus
open scoped FastNormed

/-! ## Derivatives on products -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Product

variable {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : P → X → E} {p : P} {x : X}

theorem fderiv_left_eq (hf : DifferentiableAt ℝ (uncurry f) (p, x)) (v : P) :
    fderiv ℝ (f · x) p v = fderiv ℝ (uncurry f) (p, x) (v, 0) := by
  have h := (hf.hasFDerivAt.comp (f := (·, x)) p (hasFDerivAt_prodMk_left p x)).fderiv
  exact DFunLike.congr_fun h v

theorem fderiv_right_eq (hf : DifferentiableAt ℝ (uncurry f) (p, x)) (w : X) :
    fderiv ℝ (f p) x w = fderiv ℝ (uncurry f) (p, x) (0, w) := by
  have h := (hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_right p x)).fderiv
  exact DFunLike.congr_fun h w

theorem fderiv_uncurry_add (hf : DifferentiableAt ℝ (uncurry f) (p, x)) (v : P) (w : X) :
    fderiv ℝ (uncurry f) (p, x) (v, w) =
      fderiv ℝ (f · x) p v + fderiv ℝ (f p) x w := by
  rw [fderiv_left_eq hf, fderiv_right_eq hf, ← map_add]
  simp

private theorem fderiv_eval_right {q : P → X →L[ℝ] E}
    (hq : DifferentiableAt ℝ q p) (v : P) (w : X) :
    fderiv ℝ (fun u => q u w) p v = fderiv ℝ q p v w :=
  let L := ContinuousLinearMap.apply ℝ E w
  DFunLike.congr_fun (L.hasFDerivAt.comp p hq.hasFDerivAt).fderiv v

/-- Symmetry of mixed derivatives on a product. -/
theorem fderiv_left_right (hf : ContDiffAt ℝ 2 (uncurry f) (p, x)) (v : P) (w : X) :
    fderiv ℝ (fun q => fderiv ℝ (f q) x w) p v =
      fderiv ℝ (fun y => fderiv ℝ (f · y) p v) x w := by
  let D (a : P × X) (q : P) (y : X) := fderiv ℝ (uncurry f) (q, y) a
  have hD a : DifferentiableAt ℝ (uncurry (D a)) (p, x) :=
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have h₀ := (hf.eventually (by decide)).mono
    (fun _ h => h.differentiableAt (by decide))
  have hl : (fun q => fderiv ℝ (f q) x w) =ᶠ[𝓝 p] (D (0, w) · x) := by
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h₀] with q hq
    exact fderiv_right_eq hq w
  have hr : (fun y => fderiv ℝ (f · y) p v) =ᶠ[𝓝 x] D (v, 0) p := by
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h₀] with y hy
    exact fderiv_left_eq hy v
  have DD a b : fderiv ℝ (uncurry (D a)) (p, x) b =
      fderiv ℝ (fderiv ℝ (uncurry f)) (p, x) b a :=
    fderiv_eval_right ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero) b a
  rw [hl.fderiv_eq, hr.fderiv_eq, fderiv_left_eq (hD _), fderiv_right_eq (hD _), DD, DD]
  exact (hf.isSymmSndFDerivAt (by simp)).eq _ _

end Product

/-! ## Families with a parameter -/

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
  {f : 𝕜 → X → E} {z : 𝕜} {x : X} {g : X → E}

/-- Commute a parameter derivative (even complex) with a derivative on a real vector space. -/
theorem hasDerivAt_fderiv (hf : ContDiffAt ℝ 2 (uncurry f) (z, x))
    (h : ∀ᶠ y in 𝓝 x, HasDerivAt (f · y) (g y) z) :
    HasDerivAt (fun t => fderiv ℝ (f t) x) (fderiv ℝ g x) z := by
  have hd : DifferentiableAt ℝ (fun t => fderiv ℝ (f t) x) z :=
    (hf.fderiv (g := fun _ => x) (m := 1) contDiffAt_const le_rfl).differentiableAt one_ne_zero
  have he (v : 𝕜) :
      fderiv ℝ (fun t => fderiv ℝ (f t) x) z v = v • fderiv ℝ g x := by
    have hi : (fun y => fderiv ℝ (f · y) z v) =ᶠ[𝓝 x] v • g := by
      filter_upwards [h] with y hy
      exact DFunLike.congr_fun (hy.hasFDerivAt.restrictScalars ℝ).fderiv v
    refine ContinuousLinearMap.ext fun w => ?_
    rw [← fderiv_eval_right hd, fderiv_left_right hf, hi.fderiv_eq, fderiv_const_smul_field]
    rfl
  rw [hasDerivAt_iff_isLittleO]
  simp_rw [← he]
  exact hasFDerivAt_iff_isLittleO.mp hd.hasFDerivAt

/-- Applied to a fixed direction. -/
theorem hasDerivAt_fderiv_apply (hf : ContDiffAt ℝ 2 (uncurry f) (z, x))
    (h : ∀ᶠ y in 𝓝 x, HasDerivAt (f · y) (g y) z) (v : X) :
    HasDerivAt (fun t => fderiv ℝ (f t) x v) (fderiv ℝ g x v) z :=
  let L : (X →L[ℝ] E) →L[𝕜] E := {
    toFun := fun A => A v
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := (ContinuousLinearMap.apply ℝ E v).continuous
  }
  L.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_fderiv hf h)

end

/-- Deformation-gradient equation for smooth families. -/
theorem hasDerivAt_deformation {f v : ℝ → E → E} (hf : ContDiff ℝ ∞ (uncurry f))
    (hv : ContDiff ℝ ∞ (uncurry v)) (h : ∀ t y, HasDerivAt (f · y) (v t (f t y)) t)
    (t : ℝ) (x : E) :
    HasDerivAt (fun s => fderiv ℝ (f s) x)
      ((fderiv ℝ (v t) (f t x)) ∘L fderiv ℝ (f t) x) t := by
  have d {g : ℝ → E → E} (hg : ContDiff ℝ ∞ (uncurry g)) : Differentiable ℝ (g t) :=
    (hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  rw [← fderiv_comp x (d hv _) (d hf x)]
  refine hasDerivAt_fderiv (hf.contDiffAt.of_le ?_) (Eventually.of_forall (h t))
  exact WithTop.coe_le_coe.mpr le_top

end

/-! ## Determinant form of the chain rule -/

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

theorem det_comp_clm (A B : E →L[𝕜] E) : (A.comp B).det = A.det * B.det :=
  LinearMap.det_comp A.toLinearMap B.toLinearMap

theorem det_fderiv_comp {g f : E → E} {x : E}
    (hg : DifferentiableAt 𝕜 g (f x)) (hf : DifferentiableAt 𝕜 f x) :
    (fderiv 𝕜 (g ∘ f) x).det = (fderiv 𝕜 g (f x)).det * (fderiv 𝕜 f x).det := by
  rw [fderiv_comp x hg hf, det_comp_clm]

end VectorCalculus

end

end OAI.Analysis
