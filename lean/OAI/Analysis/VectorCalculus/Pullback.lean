module

public import OAI.Analysis.VectorCalculus.Complex
public import OAI.Analysis.VectorCalculus.DifferentialForms
public import OAI.Analysis.VectorCalculus.Adjugate
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-! # Pullback: composition and regularity

Includes the Piola identity and commutation with exterior derivative.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace VectorCalculus
open scoped FastVector FastNormed Topology
open Filter

variable {d m n : ℕ} {𝕜 : Type} [RCLike 𝕜] {x : V d}

theorem jacobian_comp_mul {φ ψ : V d → V d} (hψ : DifferentiableAt ℝ ψ (φ x))
    (hφ : DifferentiableAt ℝ φ x) :
    jacobian (fun y => ψ (φ y)) x = jacobian ψ (φ x) * jacobian φ x := by
  rw [jacobian_comp hψ hφ, ofRealMat_real]
  rfl

theorem jacobian_id_eq (x : V d) : jacobian id x = 1 := by
  rw [jacobian_eq_fderiv, fderiv_id]
  rfl

theorem pullOne_comp {φ : V d → V m} {ψ : V m → V n}
    (hψ : DifferentiableAt ℝ ψ (φ x)) (hφ : DifferentiableAt ℝ φ x)
    (f : V n → V n 𝕜) :
    pullOne (fun y => ψ (φ y)) f x = pullOne φ (pullOne ψ f) x := by
  unfold pullOne
  rw [jacobian_comp hψ hφ, ofRealMat_real, transp_comp, ofRealMat_comp]
  rfl

theorem pullVec_comp {φ ψ : V d → V d} (hψ : DifferentiableAt ℝ ψ (φ x))
    (hφ : DifferentiableAt ℝ φ x) (f : V d → V d 𝕜) :
    pullVec (fun y => ψ (φ y)) f x = pullVec φ (pullVec ψ f) x := by
  unfold pullVec
  rw [jacobian_comp_mul hψ hφ, mat_inverse_mul_rev, ofRealMat_mul]
  rfl

theorem pullTwo_comp {φ ψ : V d → V d} (hψ : DifferentiableAt ℝ ψ (φ x))
    (hφ : DifferentiableAt ℝ φ x) (f : V d → V d 𝕜) :
    pullTwo (fun y => ψ (φ y)) f x = pullTwo φ (pullTwo ψ f) x := by
  unfold pullTwo
  rw [jacobian_comp_mul hψ hφ, adjug_mul, ofRealMat_mul]
  rfl

@[simp] theorem pullOne_id (f : V d → V d 𝕜) : pullOne id f = f := by
  funext y; rw [pullOne, jacobian_id_eq, transp_one, ofRealMat_one]; rfl

@[simp] theorem pullVec_id (f : V d → V d 𝕜) : pullVec id f = f := by
  funext y; rw [pullVec, jacobian_id_eq, mat_inverse_one, ofRealMat_one]; rfl

@[simp] theorem pullTwo_id (f : V d → V d 𝕜) : pullTwo id f = f := by
  funext y; rw [pullTwo, jacobian_id_eq, adjug_one, ofRealMat_one]; rfl

theorem pullVec_eq (φ : V d → V d) (f : V d → V d 𝕜) (x : V d) :
    pullVec φ f x = ((jacobian φ x).det)⁻¹ • pullTwo φ f x := by
  rw [pullVec, pullTwo, inverse_eq_adjug, ofRealMat_smul]
  rfl

theorem pullTwo_of_det_one {φ : V d → V d} (h : (jacobian φ x).det = 1)
    (f : V d → V d 𝕜) : pullTwo φ f x = pullVec φ f x := by
  rw [pullVec_eq, h, inv_one, one_smul]

theorem pullOne_grad {φ : V d → V m} {f : V m → 𝕜}
    (hφ : DifferentiableAt ℝ φ x) (hf : DifferentiableAt ℝ f (φ x)) :
    pullOne φ (grad f) x = grad (fun y => f (φ y)) x :=
  (grad_comp hf hφ).symm

variable {k l : WithTop ℕ∞}

section
variable {φ ψ : V d → V m} {f g : V m → V m 𝕜}

private theorem germ (A : Mat m d → Mat d m) (h : φ =ᶠ[𝓝 x] ψ)
    (hφ : ContinuousAt φ x) (e : f =ᶠ[𝓝 (φ x)] g) :
    (fun y => ofRealMat 𝕜 (A (jacobian φ y)) (f (φ y))) =ᶠ[𝓝 x]
      fun y => ofRealMat 𝕜 (A (jacobian ψ y)) (g (ψ y)) := by
  filter_upwards [eventuallyEq_diffOp (e := h) jacobian_op, e.comp_tendsto hφ, h] with y hj he hy
  change f (φ y) = _ at he
  rw [hj, he]
  simp only [Function.comp_apply, hy]

private theorem reg (A : Mat m d → Mat d m) (hφ : ContDiffAt ℝ l φ x)
    (hf : ContDiffAt ℝ k f (φ x)) (h : k + 1 ≤ l)
    (ha : ContDiffAt ℝ k A (jacobian φ x)) :
    ContDiffAt ℝ k (fun y => ofRealMat 𝕜 (A (jacobian φ y)) (f (φ y))) x :=
  contDiffAt_clm_eval ((ofRealMatCLM 𝕜).contDiff.contDiffAt.comp x
    (ha.comp x (contDiffAt_jacobian hφ h)))
    (hf.comp x (hφ.of_le ((le_self_add ..).trans h)))

theorem eventuallyEq_pullOne (h : φ =ᶠ[𝓝 x] ψ)
    (hφ : ContinuousAt φ x) (e : f =ᶠ[𝓝 (φ x)] g) :
    pullOne φ f =ᶠ[𝓝 x] pullOne ψ g :=
  germ transp h hφ e

theorem contDiffAt_pullOne (hφ : ContDiffAt ℝ l φ x)
    (hf : ContDiffAt ℝ k f (φ x)) (h : k + 1 ≤ l) :
    ContDiffAt ℝ k (pullOne φ f) x :=
  reg transp hφ hf h (transpCLM ℝ).contDiff.contDiffAt

theorem contDiff_pullOne (hφ : ContDiff ℝ l φ)
    (hf : ContDiff ℝ k f) (h : k + 1 ≤ l) :
    ContDiff ℝ k (pullOne φ f) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_pullOne hφ.contDiffAt hf.contDiffAt h

end

section
variable {φ ψ : V d → V d} {f g : V d → V d 𝕜}

theorem eventuallyEq_pullVec (h : φ =ᶠ[𝓝 x] ψ)
    (hφ : ContinuousAt φ x) (e : f =ᶠ[𝓝 (φ x)] g) :
    pullVec φ f =ᶠ[𝓝 x] pullVec ψ g :=
  germ ContinuousLinearMap.inverse h hφ e

theorem contDiffAt_pullVec (hφ : ContDiffAt ℝ l φ x)
    (hf : ContDiffAt ℝ k f (φ x)) (h : k + 1 ≤ l) (hn : (jacobian φ x).det ≠ 0) :
    ContDiffAt ℝ k (pullVec φ f) x :=
  reg ContinuousLinearMap.inverse hφ hf h (contDiffAt_inverse hn)

theorem contDiff_pullVec (hφ : ContDiff ℝ l φ)
    (hf : ContDiff ℝ k f) (h : k + 1 ≤ l) (hn : ∀ x, (jacobian φ x).det ≠ 0) :
    ContDiff ℝ k (pullVec φ f) :=
  contDiff_iff_contDiffAt.mpr fun x => contDiffAt_pullVec hφ.contDiffAt hf.contDiffAt h (hn x)

theorem eventuallyEq_pullTwo (h : φ =ᶠ[𝓝 x] ψ)
    (hφ : ContinuousAt φ x) (e : f =ᶠ[𝓝 (φ x)] g) :
    pullTwo φ f =ᶠ[𝓝 x] pullTwo ψ g :=
  germ adjug h hφ e

theorem contDiffAt_pullTwo (hφ : ContDiffAt ℝ l φ x)
    (hf : ContDiffAt ℝ k f (φ x)) (h : k + 1 ≤ l) :
    ContDiffAt ℝ k (pullTwo φ f) x :=
  reg adjug hφ hf h contDiff_adjug.contDiffAt

theorem contDiff_pullTwo (hφ : ContDiff ℝ l φ)
    (hf : ContDiff ℝ k f) (h : k + 1 ≤ l) :
    ContDiff ℝ k (pullTwo φ f) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_pullTwo hφ.contDiffAt hf.contDiffAt h

end

/-! ## Exterior derivative commutes with pullback

For curl and divergence we first show that each column of the pulling
matrix is closed; then only its value at the point appears, via principal
symbols. No invertibility is needed.
-/

namespace IsDiffOp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {D : (V d → V d 𝕜) → V d → F} {L : Fin d → V d 𝕜 →L[𝕜] F} {C : ℝ}
  {A : V d → Mat d d 𝕜} {u : V d → V d 𝕜}

private theorem columns (h : IsDiffOp D L C)
    (hc : ∀ i, DifferentiableAt ℝ (fun y => A y (unitVec i)) x ∧
      D (fun y => A y (unitVec i)) x = 0)
    (hu : DifferentiableAt ℝ u x) :
    D (fun y => A y (u y)) x =
      ∑ i, diffSym L (grad (fun y => u y i) x) (A x (unitVec i)) := by
  have dif := (differentiableAt_piLp _).mp hu
  have exp y : A y (u y) = ∑ i, u y i • A y (unitVec i) := by
    simp only [← map_smul, ← map_sum, sum_unitVec]
  simp_rw [exp]
  rw [h.sum (fun i _ => (dif i).fun_smul (hc i).1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.smul (dif i) (hc i).1, (hc i).2, smul_zero, add_zero]

/-- Intertwining criterion: the operator `D` kills each column, and
the symbol transforms correctly. -/
theorem pull (h : IsDiffOp D L C) {φ : V d → V d} (B : F →L[𝕜] F)
    (hc : ∀ i, DifferentiableAt ℝ (fun y => A y (unitVec i)) x ∧
      D (fun y => A y (unitVec i)) x = 0)
    (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u (φ x))
    (hs : ∀ ξ v, diffSym L (transp (ofRealMat 𝕜 (jacobian φ x)) ξ) (A x v) =
      B (diffSym L ξ v)) :
    D (fun y => A y (u (φ y))) x = B (D u (φ x)) := by
  have exp : D u (φ x) = ∑ i, diffSym L (grad (fun y => u y i) (φ x)) (unitVec i) :=
    h.columns (A := fun _ => 1)
      (fun _ => ⟨differentiableAt_const _, h.const ..⟩) hu
  rw [h.columns (u := fun y => u (φ y)) hc (hu.comp x hφ), exp, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [grad_comp ((differentiableAt_piLp _).mp hu i) hφ, ofRealMat_transp, hs]

end IsDiffOp

section
variable {φ : R3 → V 3 𝕜} {x : R3}

private theorem closed_one (h : ContDiffAt ℝ 2 φ x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y => transp (jacobian φ y) (unitVec i)) x ∧
    curl (fun y => transp (jacobian φ y) (unitVec i)) x = 0 := by
  let v : V 3 𝕜 := unitVec i
  have hd : ContDiffAt ℝ 2 (fun y => dot (φ y) v) x := contDiffAt_dot h contDiffAt_const
  have eq : grad (fun y => dot (φ y) v) =ᶠ[𝓝 x] fun y => transp (jacobian φ y) v := by
    filter_upwards [h.eventually (by decide)] with y hy
    rw [grad_dot (hy.differentiableAt (by decide)) (differentiableAt_const v), jacobian_op.const,
      transp_zero]
    simp
  exact ⟨((contDiffAt_grad hd (k := 1) le_rfl).differentiableAt
    one_ne_zero).congr_of_eventuallyEq eq.symm,
    (curl_op.congr eq.symm).trans (curl_grad hd)⟩

private theorem closed_two (h : ContDiffAt ℝ 2 φ x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y => adjug (jacobian φ y) (unitVec i)) x ∧
    coordDivergence (fun y => adjug (jacobian φ y) (unitVec i)) x = 0 := by
  simp_rw [adjug_unitVec]
  obtain ⟨d, e⟩ := closed_one h (i + 1)
  obtain ⟨d', e'⟩ := closed_one h (i + 2)
  exact ⟨differentiableAt_cross d d', by simp [coordDivergence_cross d d', e, e']⟩

/-- Piola identity: each column of the adjugate is divergence free. -/
theorem piola_column (h : ContDiffAt ℝ 2 φ x) (i : Fin 3) :
    coordDivergence (fun y => adjug (jacobian φ y) (unitVec i)) x = 0 :=
  (closed_two h i).2

end

section
variable {φ : R3 → R3} {u : R3 → V 3 𝕜} {x : R3}

theorem curl_pullOne (hφ : ContDiffAt ℝ 2 φ x) (hu : DifferentiableAt ℝ u (φ x)) :
    curl (pullOne φ u) x = pullTwo φ (curl u) x := by
  have c := closed_one ((ofRealVec 𝕜).contDiff.contDiffAt.fun_comp x hφ)
  simp_rw [jacobian_ofRealVec] at c
  unfold pullOne pullTwo
  simp only [ofRealMat_transp, ofRealMat_adjug]
  exact curl_op.pull _ c (hφ.differentiableAt (by decide)) hu (by simp [adjug_cross])

theorem coordDivergence_pullTwo (hφ : ContDiffAt ℝ 2 φ x) (hu : DifferentiableAt ℝ u (φ x)) :
    coordDivergence (pullTwo φ u) x = RCLike.ofReal (jacobian φ x).det * coordDivergence u (φ x) := by
  have c := closed_two ((ofRealVec 𝕜).contDiff.contDiffAt.fun_comp x hφ)
  simp_rw [jacobian_ofRealVec] at c
  unfold pullTwo
  simp only [ofRealMat_adjug, ← det_ofRealMat]
  refine coordDivergence_op.pull (.mul 𝕜 𝕜 _) c (hφ.differentiableAt (by decide)) hu (fun ξ v => ?_)
  rw [divgSym, divgSym, dot_transp, ← mul_apply_eq_comp, mul_adjug]
  exact dot_smul_right ..

end

/-! ## Pushing divergence-free forms along local charts -/

open Set
variable {φ u v : R3 → R3}

theorem pullTwo_of_push {φ u : V d → V d} {x b : V d} (hd : (fderiv ℝ φ x).det ≠ 0)
    (h : u (φ x) = (fderiv ℝ φ x).det⁻¹ • (fderiv ℝ φ x) b) :
    pullTwo φ u x = b := by
  rw [pullTwo, ofRealMat_real, jacobian_eq_fderiv, h, map_smul, ← mul_apply_eq_comp, adjug_mul_self]
  exact inv_smul_smul₀ hd _

theorem coordDivergence_of_push {S : Set R3} (hop : IsOpen S) (hφ : ContDiff ℝ 2 φ)
    (hd : ∀ x ∈ S, (fderiv ℝ φ x).det ≠ 0) (hu : Differentiable ℝ u)
    (hs : tsupport u ⊆ φ '' S)
    (he : ∀ x ∈ S, u (φ x) = (fderiv ℝ φ x).det⁻¹ • (fderiv ℝ φ x) (v x))
    (hv : coordDivergence v = 0) : coordDivergence u = 0 := by
  have hp : EqOn (pullTwo φ u) v S := fun _ hx => pullTwo_of_push (hd _ hx) (he _ hx)
  funext z
  by_contra ne
  obtain ⟨x, hx, rfl⟩ := hs (coordDivergence_op.tsupport_subset (subset_closure ne))
  have piola := coordDivergence_pullTwo (x := x) hφ.contDiffAt (hu _)
  rw [coordDivergence_op.congr (hp.eventuallyEq_of_mem (hop.mem_nhds hx)),
    hv, jacobian_eq_fderiv] at piola
  exact mul_ne_zero (hd x hx) ne piola.symm

end VectorCalculus

end

end OAI.Analysis
