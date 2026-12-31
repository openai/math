module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal
public import Mathlib.Analysis.Calculus.Deriv.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Calculus for gradients and the wave principal part

Product and chain rules; the matrix parameter in `wavePrincipal` is frozen at the point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set Matrix
open scoped Topology ContDiff

open Extensions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {n : ℕ} (g : Mat n n) {u v : V n → E} {φ : V n → ℝ} {x : V n}

lemma sum_smul_grad (u : V n → E) (x w : V n) :
    ∑ i, w i • grad u x i = fderiv ℝ u x w :=
  (fderiv_apply_eq_sum_pd u x w).symm

lemma grad_dot (φ : V n → ℝ) (x w : V n) :
    grad φ x ⬝ᵥ w = fderiv ℝ φ x w := by
  rw [dotProduct_comm]
  exact sum_smul_grad φ x w

private lemma cross (φ : V n → ℝ) (u : V n → E) (x : V n) :
    ∑ i, ∑ j, g i j • pd j φ x • pd i u x = fderiv ℝ u x (g *ᵥ grad φ x) := by
  rw [← sum_smul_grad]
  simp only [mulVec, dotProduct, grad, Finset.sum_smul, mul_smul]

private lemma cross_swap (φ : V n → ℝ) (u : V n → E) (x : V n) :
    ∑ i, ∑ j, g i j • pd i φ x • pd j u x = fderiv ℝ u x (gᵀ *ᵥ grad φ x) := by
  rw [Finset.sum_comm]
  exact cross gᵀ φ u x

lemma grad_comp {f : E → F} (hf : DifferentiableAt ℝ f (u x)) (hu : DifferentiableAt ℝ u x) :
    grad (fun y => f (u y)) x = fun i => fderiv ℝ f (u x) (grad u x i) :=
  funext fun _ => pd_fun_comp hf hu

lemma grad_comp_deriv {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f (φ x))
    (hφ : DifferentiableAt ℝ φ x) :
    grad (fun y => f (φ y)) x = deriv f (φ x) • grad φ x := by
  rw [grad_comp hf hφ]
  funext i
  rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  rfl

lemma grad_clm (L : E →L[ℝ] F) (hu : DifferentiableAt ℝ u x) :
    grad (fun y => L (u y)) x = fun i => L (grad u x i) :=
  funext fun _ => pd_clm_comp L hu

lemma grad_const (c : E) (x : V n) : grad (fun _ => c) x = 0 :=
  funext fun _ => pd_const c

lemma grad_add (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    grad (fun y => u y + v y) x = grad u x + grad v x :=
  funext fun _ => pd_fun_add hu hv

lemma grad_const_smul (a : ℝ) (u : V n → E) (x) :
    grad (fun y => a • u y) x = a • grad u x :=
  funext fun _ => pd_fun_const_smul a

lemma grad_smul (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) :
    grad (fun y => φ y • u y) x =
      φ x • grad u x + fun i => grad φ x i • u x :=
  funext fun _ => (pd_fun_smul hφ hu).trans (add_comm _ _)

section Regularity

open scoped Matrix.Norms.Elementwise

lemma Extensions.ContDiffAt.grad {k l : ℕ∞ω} (hu : ContDiffAt ℝ l u x) (h : k + 1 ≤ l) :
    ContDiffAt ℝ k (grad u) x :=
  contDiffAt_pi.mpr (fun i => hu.pd i h)

lemma Extensions.ContDiffAt.wavePrincipal {k l : ℕ∞ω} {a : V n → Mat n n}
    (ha : ContDiffAt ℝ k a x) (hu : ContDiffAt ℝ l u x) (h : k + 2 ≤ l) :
    ContDiffAt ℝ k (fun y => wavePrincipal (a y) u y) x := by
  have hh : k + 1 + 1 ≤ l := by simpa only [add_assoc, one_add_one_eq_two] using h
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.smul ?_
    ((hu.pd j hh).pd i le_rfl)
  change ContDiffAt ℝ k (fun y i j => a y i j) x at ha
  exact contDiffAt_pi.mp (contDiffAt_pi.mp ha i) j

end Regularity

lemma wavePrincipal_eq_of_grad {w : V n → Fin n → E}
    (h : grad u =ᶠ[𝓝 x] w) :
    wavePrincipal g u x = ∑ i, ∑ j, g i j • grad (fun y => w y j) x i := by
  have hij (i j) : pd i (pd j u) x = grad (fun y => w y j) x i := by
    have hj : pd j u =ᶠ[𝓝 x] (fun y => w y j) := h.mono fun _ hy => congrFun hy j
    exact hj.pd_eq
  simp only [wavePrincipal, hij]

lemma wavePrincipal_const (c : E) (x : V n) :
    wavePrincipal g (fun _ => c) x = 0 := by
  have h : grad (fun _ => c) =ᶠ[𝓝 x] (fun _ => 0) := Eventually.of_forall (grad_const c)
  rw [wavePrincipal_eq_of_grad g h]
  simp only [grad_const, Pi.zero_apply, smul_zero, Finset.sum_const_zero]

private lemma diff_pd (hu : ContDiffAt ℝ 2 u x) (j) :
    DifferentiableAt ℝ (pd j u) x :=
  (hu.pd j (m := 1) (by norm_num)).differentiableAt one_ne_zero

private lemma diff (hu : ContDiffAt ℝ 2 u x) : DifferentiableAt ℝ u x :=
  hu.differentiableAt (by norm_num)

private lemma eventually_diff (hu : ContDiffAt ℝ 2 u x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
  (hu.eventually (by simp)).mono fun _ hy => diff hy

lemma wavePrincipal_clm (L : E →L[ℝ] F) (hu : ContDiffAt ℝ 2 u x) :
    wavePrincipal g (fun y => L (u y)) x = L (wavePrincipal g u x) := by
  have h : grad (fun y => L (u y)) =ᶠ[𝓝 x] (fun y j => L (pd j u y)) :=
    (eventually_diff hu).mono fun _ hy => grad_clm L hy
  rw [wavePrincipal_eq_of_grad g h]
  simp only [grad_clm L (diff_pd hu _), wavePrincipal, map_sum, map_smul]
  rfl

private lemma sum_wave (a : ℝ) (u : V n → E) (x : V n) :
    ∑ i, ∑ j, g i j • a • pd i (pd j u) x = a • wavePrincipal g u x := by
  have swap (i j) := smul_comm a (g i j) (pd i (pd j u) x)
  simp only [wavePrincipal, Finset.smul_sum, swap]

lemma wavePrincipal_const_smul (a : ℝ) (u : V n → E) (x) :
    wavePrincipal g (fun y => a • u y) x = a • wavePrincipal g u x := by
  have h : grad (fun y => a • u y) =ᶠ[𝓝 x] (fun y j => a • pd j u y) :=
    Eventually.of_forall (grad_const_smul a u)
  rw [wavePrincipal_eq_of_grad g h]
  simp only [grad_const_smul]
  exact sum_wave g a u x

lemma wavePrincipal_add (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    wavePrincipal g (fun y => u y + v y) x = wavePrincipal g u x + wavePrincipal g v x := by
  have h : grad (fun y => u y + v y) =ᶠ[𝓝 x] (fun y j => pd j u y + pd j v y) :=
    ((eventually_diff hu).and (eventually_diff hv)).mono fun _ hy => grad_add hy.1 hy.2
  rw [wavePrincipal_eq_of_grad g h]
  simp only [grad_add (diff_pd hu _) (diff_pd hv _), Pi.add_apply, smul_add, Finset.sum_add_distrib]
  rfl

lemma wavePrincipal_sub (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    wavePrincipal g (fun y => u y - v y) x = wavePrincipal g u x - wavePrincipal g v x := by
  simp only [sub_eq_add_neg]
  rw [wavePrincipal_add g hu hv.neg]
  have h : wavePrincipal g (-v) x = -wavePrincipal g v x :=
    wavePrincipal_clm g (-ContinuousLinearMap.id ℝ E) hv
  exact congrArg (_ + ·) h

lemma wavePrincipal_smul (hs : g.IsSymm) (hφ : ContDiffAt ℝ 2 φ x)
    (hu : ContDiffAt ℝ 2 u x) :
    wavePrincipal g (fun y => φ y • u y) x =
      φ x • wavePrincipal g u x + (2 : ℝ) • fderiv ℝ u x (g *ᵥ grad φ x)
      + wavePrincipal g φ x • u x := by
  have h : grad (fun y => φ y • u y) =ᶠ[𝓝 x]
      (fun y j => φ y • pd j u y + pd j φ y • u y) :=
    ((eventually_diff hφ).and (eventually_diff hu)).mono fun _ hy => grad_smul hy.1 hy.2
  have step (i j) :
      grad (fun y => φ y • pd j u y + pd j φ y • u y) x i =
      (φ x • pd i (pd j u) x + pd i φ x • pd j u x)
      + (pd j φ x • pd i u x + pd i (pd j φ) x • u x) := by
    rw [grad_add ((diff hφ).fun_smul (diff_pd hu j)) ((diff_pd hφ j).fun_smul (diff hu)),
        grad_smul (diff hφ) (diff_pd hu j), grad_smul (diff_pd hφ j) (diff hu)]
    rfl
  rw [wavePrincipal_eq_of_grad g h]
  simp only [step, smul_add, Finset.sum_add_distrib, cross, cross_swap, hs.eq, sum_wave]
  simp only [wavePrincipal, Finset.sum_smul, smul_assoc, two_smul, add_assoc]

lemma wavePrincipal_comp_deriv {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f (φ x))
    (hφ : ContDiffAt ℝ 2 φ x) :
    wavePrincipal g (fun y => f (φ y)) x =
      deriv f (φ x) * wavePrincipal g φ x +
      deriv (deriv f) (φ x) * (grad φ x ⬝ᵥ (g *ᵥ grad φ x)) := by
  have hfd : DifferentiableAt ℝ (deriv f) (φ x) := by
    have : ContDiffAt ℝ 1 (deriv f) (φ x) :=
      (hf.fderiv_right (by norm_num)).clm_apply (contDiffAt_const (c := 1))
    exact this.differentiableAt one_ne_zero
  have h : grad (fun y => f (φ y)) =ᶠ[𝓝 x] (fun y j => deriv f (φ y) • pd j φ y) := by
    filter_upwards [eventually_diff hφ,
      hφ.continuousAt.eventually (hf.eventually (by simp))] with y hy hf'
    exact grad_comp_deriv (hf'.differentiableAt (by norm_num)) hy
  let ψ (y) := deriv f (φ y)
  have step (i j) : grad (fun y => deriv f (φ y) • pd j φ y) x i =
      deriv f (φ x) • pd i (pd j φ) x + pd i ψ x • pd j φ x :=
    congrFun (grad_smul (hfd.comp x (diff hφ)) (diff_pd hφ j)) i
  rw [wavePrincipal_eq_of_grad g h]
  simp only [step, smul_add, Finset.sum_add_distrib, cross_swap]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact sum_wave g (deriv f (φ x)) φ x
  · have hψ : grad ψ x = _ := grad_comp_deriv hfd (diff hφ)
    rw [← grad_dot, dotProduct_mulVec, vecMul_transpose, dotProduct_comm,
      hψ, smul_dotProduct, smul_eq_mul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
