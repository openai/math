module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Hessian in coordinates

Evaluation on vectors (`Coord.bil_hessian`), naturality
(`Coord.IsMetricAt.hessian_pullback`), and scalar chain rule
(`Coord.bil_hessian_comp`). Also `fderiv_fderiv_comp` and
`fderiv_jacmat_mulVec`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix
public section

open Filter
open scoped ContDiff Topology Matrix FastInstances

section
variable {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma fderiv_fderiv_comp {f : E → F} {g : F → G} {x : E}
    (hg : ContDiffAt ℝ 2 g (f x)) (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (fderiv ℝ (g ∘ f)) x u v =
    fderiv ℝ g (f x) (fderiv ℝ (fderiv ℝ f) x u v) +
    fderiv ℝ (fderiv ℝ g) (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) := by
  have h1 : (2 : ℕ∞ω) ≠ 0 := by decide
  have df := hf.differentiableAt h1
  have dg' := (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have df' := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h : fderiv ℝ (g ∘ f) =ᶠ[𝓝 x] fun y =>
      ((fderiv ℝ g ∘ f) y).comp (fderiv ℝ f y) := by
    have ne : (2 : ℕ∞ω) ≠ ∞ := by decide
    filter_upwards [hf.eventually ne, hf.continuousAt.eventually (hg.eventually ne)]
      with y h k
    exact fderiv_comp y (k.differentiableAt h1) (h.differentiableAt h1)
  rw [h.fderiv_eq, fderiv_clm_comp (dg'.comp x df) df', fderiv_comp x dg' df]
  rfl

end

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise in
lemma fderiv_jacmat_mulVec {m n : ℕ} (f : V m → V n) (x u v : V m) :
    (fderiv ℝ (jacmat f) x u) *ᵥ v = fderiv ℝ (fderiv ℝ f) x u v := by
  have h : matCL n m ∘ jacmat f = fderiv ℝ f := funext (matCL_jacmat f)
  rw [← h, ContinuousLinearEquiv.comp_fderiv]
  rfl

namespace Coord
open SmoothBranching.Extensions

variable {n : ℕ} {g h : V n → Mat n n} {u v : V n → ℝ} {x : V n}

lemma bil_hessian (hu : ContDiffAt ℝ 2 u x) (a b : V n) :
    bil (hessian g u x) a b = fderiv ℝ (fderiv ℝ u) x a b -
      fderiv ℝ u x (christApply g x a b) := by
  rw [← sum_smul_single_one a]
  simp only [bil_sum_left, bil_smul_left, map_sum, map_smul,
    sum_apply, smul_apply,
    christApply_sum_left, christApply_smul_left,
    ← Finset.sum_sub_distrib, ← smul_sub]
  refine Finset.sum_congr rfl fun i _ => congrArg (a i * ·) ?_
  rw [← sum_smul_single_one b]
  simp only [bil_sum_right, bil_smul_right, map_sum, map_smul,
    christApply_sum_right, christApply_smul_right,
    ← Finset.sum_sub_distrib, ← smul_sub]
  refine Finset.sum_congr rfl fun j _ => congrArg (b j * ·) ?_
  rw [bil_single, ← pd_pd_eq hu, fderiv_apply_eq_sum_pd]
  simp only [christApply_single]
  rfl

lemma hessian_congr (hg : g =ᶠ[𝓝 x] h) (hu : u =ᶠ[𝓝 x] v) :
    hessian g u x = hessian h v x := by
  simp only [hessian, christ_congr hg, hu.pd_eq, (hu.pd _).pd_eq]

lemma IsMetricAt.hessian_pullback [CurvatureAPI] {f : V n → V n}
    (hg : IsMetricAt 1 g (f x)) (hf : ContDiffAt ℝ 2 f x)
    (hn : (jacmat f x).det ≠ 0) (hu : ContDiffAt ℝ 2 u (f x)) :
    hessian (pullback f g) (u ∘ f) x = pull (hessian g u (f x)) (jacmat f x) := by
  refine bil_ext fun a b => ?_
  have h := hg.christApply_pullback hf hn a b
  rw [fderiv_jacmat_mulVec, jacmat_mulVec] at h
  rw [bil_hessian (hu.comp x hf), fderiv_fderiv_comp hu hf,
    fderiv_comp x (hu.differentiableAt (by decide)) (hf.differentiableAt (by decide)),
    ContinuousLinearMap.comp_apply, h, map_add, bil_pull, bil_hessian hu]
  simp only [jacmat_mulVec]
  abel

lemma bil_hessian_clm (L : V n →L[ℝ] ℝ) (a b : V n) :
    bil (hessian g L x) a b = -L (christApply g x a b) := by
  rw [bil_hessian L.contDiff.contDiffAt, show fderiv ℝ (⇑L) = fun _ => L from
      funext fun _ => L.fderiv, fderiv_fun_const]
  exact zero_sub _

lemma bil_hessian_proj (i : Fin n) (a b : V n) :
    bil (hessian g (fun z => z i) x) a b = -christApply g x a b i :=
  bil_hessian_clm (ContinuousLinearMap.proj i) a b

private lemma ff {F : ℝ → ℝ} {y : ℝ} (h : ContDiffAt ℝ 2 F y) (a b : ℝ) :
    fderiv ℝ (fderiv ℝ F) y a b = a * (b * deriv (deriv F) y) := by
  have hd := (h.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have e := fderiv_clm_apply hd (differentiableAt_const (1 : ℝ))
  rw [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add] at e
  rw [← fderiv_apply_one_eq_deriv, show deriv F = fun z => fderiv ℝ F z 1 from
    funext (fun _ => fderiv_apply_one_eq_deriv.symm), e]
  change _ = a • (b • fderiv ℝ (fderiv ℝ F) y 1 1)
  rw [← map_smul, ← smul_apply, ← map_smul, smul_eq_mul, mul_one, smul_eq_mul, mul_one]

lemma bil_hessian_comp {F : ℝ → ℝ} (h : ContDiffAt ℝ 2 F (u x))
    (hu : ContDiffAt ℝ 2 u x) (a b : V n) :
    bil (hessian g (F ∘ u) x) a b = deriv F (u x) * bil (hessian g u x) a b +
      deriv (deriv F) (u x) * fderiv ℝ u x a * fderiv ℝ u x b := by
  rw [bil_hessian (h.comp x hu), fderiv_fderiv_comp h hu, ff h,
    fderiv_comp x (h.differentiableAt (by decide)) (hu.differentiableAt (by decide)),
    ContinuousLinearMap.comp_apply, ← toSpanSingleton_deriv, bil_hessian hu]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

end Coord

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
