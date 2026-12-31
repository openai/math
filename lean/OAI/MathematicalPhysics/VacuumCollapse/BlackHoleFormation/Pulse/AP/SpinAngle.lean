module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinFiber
public import Mathlib.LinearAlgebra.CrossProduct
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
-- Private import with bodies to allow reducing complex products in vring.
import all Mathlib.Basic.Complex.Basic

/-! # Geometry of spin frames -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped SmoothBranching.VRing

open Filter
open Complex (I)
open scoped Topology ContDiff ComplexConjugate SmoothBranching.FastInstances

open scoped Matrix

variable {u : Q} {m : ℕ∞ω} {c : ℂ}

/-! ### Differentiating spin rational functions -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma spin_fderiv_poly {f : Q → E} (hd : DifferentiableAt ℝ f u)
    (v : Q) (d r : E)
    (hp : ∀ᶠ t : ℝ in 𝓝 0, f (u + t • v) = f u + t • (d + t • r)) :
    fderiv ℝ f u v = d := by
  have dt := hasDerivAt_id' (0:ℝ)
  have dv : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa only [one_smul] using (dt.smul_const v).const_add u
  have df : HasFDerivAt f (fderiv ℝ f u) (u + (0:ℝ) • v) := by simpa using hd.hasFDerivAt
  have dp := (dt.smul ((dt.smul_const r).const_add d)).const_add (f u)
  simpa using (df.comp_hasDerivAt 0 dv).unique (dp.congr_of_eventuallyEq hp)

lemma fderiv_qsq (u v : Q) :
    fderiv ℝ qsq u v = 2 * (conj u.1 * v.1 + conj u.2 * v.2).re := by
  apply spin_fderiv_poly (contDiff_qsq.differentiable one_ne_zero u) v _ (qsq v)
  exact .of_forall fun t => by vring

lemma spin_fderiv_num {f : Q → E} (hd : DifferentiableAt ℝ f u) (hu : u ≠ 0)
    (g : Q → E) (hg : ∀ u, u ≠ 0 → f u = (qsq u)⁻¹ • g u)
    (v : Q) (d r : E) (hp : ∀ t : ℝ, g (u + t • v) = g u + t • (d + t • r)) :
    fderiv ℝ f u v = (qsq u)⁻¹ • (d - fderiv ℝ qsq u v • f u) := by
  have dq := contDiff_qsq.differentiable one_ne_zero u
  have hgf (x) (hx : x ≠ 0) : qsq x • f x = g x := by
    rw [hg x hx, smul_smul, mul_inv_cancel₀ (qsq_pos hx).ne', one_smul]
  have he : fderiv ℝ (fun x => qsq x • f x) u v = d := by
    apply spin_fderiv_poly (dq.smul hd) v d r
    have ht : Tendsto (fun t : ℝ => u + t • v) (𝓝 0) (𝓝 u) := by
      have hc : Continuous (fun t : ℝ => u + t • v) :=
        continuous_const.add (continuous_id'.smul continuous_const)
      simpa using hc.tendsto 0
    filter_upwards [ht.eventually (eventually_ne_nhds hu)] with t ht
    rw [Pi.smul_apply', Pi.smul_apply', hgf _ ht, hgf _ hu, hp]
  rw [fderiv_fun_smul dq hd] at he
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at he
  rw [← he, add_sub_cancel_right, smul_smul, qsq_inv_mul hu, one_smul]

lemma fderiv_qsq_horiz (u : Q) (a : ℂ) : fderiv ℝ qsq u (a • horiz u) = 0 := by
  rw [fderiv_qsq]
  vring

private lemma horiz_num {f : Q → E} (hd : DifferentiableAt ℝ f u) (hu : u ≠ 0)
    (g : Q → E) (hg : ∀ u, u ≠ 0 → f u = (qsq u)⁻¹ • g u) (a : ℂ) (d : E)
    (hp : ∀ t : ℝ, g (u + t • a • horiz u) =
      g u + t • (d + t • g (a • horiz u))) :
    fderiv ℝ f u (a • horiz u) = (qsq u)⁻¹ • d := by
  rw [spin_fderiv_num hd hu g hg _ d _ hp, fderiv_qsq_horiz, zero_smul, sub_zero]

end

/-! ### Frame derivatives -/

private def tangents (u : Q) : Fin 3 → ℂ :=
  ![-2 * u.1 * u.2, u.1^2 - u.2^2, I * (u.1^2 + u.2^2)]

private def tOne (u : Q) : V 3 := fun i => (tangents u i).re
private def tTwo (u : Q) : V 3 := fun i => (tangents u i).im

lemma differentiableAt_n (hu : u ≠ 0) : DifferentiableAt ℝ n u :=
  (contDiffAt_n hu).differentiableAt one_ne_zero

private lemma eOne_eq (hu : u ≠ 0) : eOne u = (qsq u)⁻¹ • tOne u := by
  unfold eOne
  rw [← one_smul ℂ (horiz u)]
  exact horiz_num (differentiableAt_n hu) hu hopfN (fun _ _ => rfl) 1 (tOne u)
    (fun t => by vring)

private lemma eTwo_eq (hu : u ≠ 0) : eTwo u = (qsq u)⁻¹ • tTwo u :=
  horiz_num (differentiableAt_n hu) hu hopfN (fun _ _ => rfl) I (tTwo u)
    (fun t => by vring)

lemma contDiffAt_eOne (hu : u ≠ 0) : ContDiffAt ℝ m eOne u := by
  exact ((contDiffAt_n hu).fderiv_right le_rfl).clm_apply contDiff_horiz.contDiffAt

lemma contDiffAt_eTwo (hu : u ≠ 0) : ContDiffAt ℝ m eTwo u := by
  exact ((contDiffAt_n hu).fderiv_right le_rfl).clm_apply
    ((contDiffAt_const (c := I)).smul contDiff_horiz.contDiffAt)

lemma fderiv_eOne_horiz (hu : u ≠ 0) (a : ℂ) :
    fderiv ℝ eOne u (a • horiz u) = -a.re • n u := by
  rw [n_eq, smul_comm]
  exact horiz_num ((contDiffAt_eOne hu).differentiableAt one_ne_zero) hu tOne
    (fun _ h => eOne_eq h) a (-a.re • hopfN u) (fun t => by vring)

lemma fderiv_eTwo_horiz (hu : u ≠ 0) (a : ℂ) :
    fderiv ℝ eTwo u (a • horiz u) = -a.im • n u := by
  rw [n_eq, smul_comm]
  exact horiz_num ((contDiffAt_eTwo hu).differentiableAt one_ne_zero) hu tTwo
    (fun _ h => eTwo_eq h) a (-a.im • hopfN u) (fun t => by vring)

lemma n_dot_fderiv_n (hu : u ≠ 0) (v : Q) : n u ⬝ᵥ fderiv ℝ n u v = 0 := by
  have h : ((fun x => rad x ^ 2) ∘ n) =ᶠ[𝓝 u] (fun _ => (1:ℝ)) := by
    filter_upwards [eventually_ne_nhds hu] with w hw
    simp [rad_n hw]
  have hd := DFunLike.congr_fun (h.fderiv_eq (𝕜 := ℝ)) v
  rw [fderiv_comp u (contDiff_sq_rad.differentiable one_ne_zero _) (differentiableAt_n hu),
    ContinuousLinearMap.comp_apply, fderiv_sq_rad] at hd
  simpa using hd

lemma fderiv_n_vertical (hu : u ≠ 0) (a : ℂ) : fderiv ℝ n u (a • u) = 0 :=
  vertical_eq (differentiableAt_n hu).hasFDerivAt (fun _ hc => n_smul hc u)
    (hasDerivAt_const ..)

lemma fderiv_n_horiz (u : Q) (a : ℂ) :
    fderiv ℝ n u (a • horiz u) = a.re • eOne u + a.im • eTwo u := by
  rw [complex_smul_frame, map_add, map_smul, map_smul]
  rfl

/-! ### Oriented frame -/

lemma n_dot_eOne (hu : u ≠ 0) : n u ⬝ᵥ eOne u = 0 := n_dot_fderiv_n hu _

lemma n_dot_eTwo (hu : u ≠ 0) : n u ⬝ᵥ eTwo u = 0 := n_dot_fderiv_n hu _

lemma eOne_dot_n (hu : u ≠ 0) : eOne u ⬝ᵥ n u = 0 := by rw [dotProduct_comm, n_dot_eOne hu]

lemma eTwo_dot_n (hu : u ≠ 0) : eTwo u ⬝ᵥ n u = 0 := by rw [dotProduct_comm, n_dot_eTwo hu]

lemma eOne_dot_eOne (hu : u ≠ 0) : eOne u ⬝ᵥ eOne u = 1 := by
  rw [eOne_eq hu, dotProduct, Fin.sum_univ_three]
  vring_mod [qsq_inv_mul hu]

lemma n_cross_eOne (hu : u ≠ 0) : n u ⨯₃ eOne u = eTwo u := by
  rw [eOne_eq hu, eTwo_eq hu]
  vring_mod [qsq_inv_mul hu]

lemma eOne_dot_eTwo (hu : u ≠ 0) : eOne u ⬝ᵥ eTwo u = 0 := by
  rw [← n_cross_eOne hu, dot_cross_self]

lemma eTwo_dot_eOne (hu : u ≠ 0) : eTwo u ⬝ᵥ eOne u = 0 := by rw [dotProduct_comm, eOne_dot_eTwo hu]

lemma eTwo_dot_eTwo (hu : u ≠ 0) : eTwo u ⬝ᵥ eTwo u = 1 := by
  rw [← n_cross_eOne hu, cross_dot_cross, n_dot_n hu, n_dot_eOne hu,
    eOne_dot_eOne hu, one_mul, zero_mul, sub_zero]

lemma eOne_cross_eTwo (hu : u ≠ 0) : eOne u ⨯₃ eTwo u = n u := by
  rw [← n_cross_eOne hu, cross_cross_eq_smul_sub_smul', eOne_dot_eOne hu, n_dot_eOne hu,
    one_smul, zero_smul, sub_zero]

lemma eTwo_cross_n (hu : u ≠ 0) : eTwo u ⨯₃ n u = eOne u := by
  rw [← n_cross_eOne hu, cross_cross_eq_smul_sub_smul, n_dot_n hu, eOne_dot_n hu,
    one_smul, zero_smul, sub_zero]

private lemma cross_expansion (x y z a : V 3) :
    (x ⬝ᵥ a) • (y ⨯₃ z) + (y ⬝ᵥ a) • (z ⨯₃ x) + (z ⬝ᵥ a) • (x ⨯₃ y) =
    (x ⬝ᵥ y ⨯₃ z) • a := by
  simp only [dotProduct, Fin.sum_univ_three]
  vring

lemma spin_basis (hu : u ≠ 0) (a : V 3) :
    (n u ⬝ᵥ a) • n u + (eOne u ⬝ᵥ a) • eOne u + (eTwo u ⬝ᵥ a) • eTwo u = a := by
  simpa only [eOne_cross_eTwo hu, eTwo_cross_n hu, n_cross_eOne hu, n_dot_n hu, one_smul]
    using cross_expansion (n u) (eOne u) (eTwo u) a

lemma fderiv_n_smul (hc : c ≠ 0) (u v : Q) :
    fderiv ℝ n (c • u) (c • v) = fderiv ℝ n u v := by
  let e : Q ≃L[ℝ] Q := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  have he : n ∘ e = n := funext (n_smul hc)
  have h := e.comp_right_fderiv (f := n) (x := u)
  rw [he] at h
  exact DFunLike.congr_fun h.symm v

private lemma horiz_rot (hc : c ≠ 0) (u : Q) :
    horiz (c • u) = c • conj (rot c) • horiz u := by
  rw [horiz_smul, smul_smul, conj_rot, rot, inv_div, mul_div_cancel₀ _ hc]

set_option linter.unusedVariables false in
lemma eOne_smul (hc : c ≠ 0) (hu : u ≠ 0) :
    eOne (c • u) = (rot c).re • eOne u - (rot c).im • eTwo u := by
  unfold eOne
  rw [horiz_rot hc, fderiv_n_smul hc, fderiv_n_horiz, Complex.conj_re, Complex.conj_im, neg_smul]
  rfl

set_option linter.unusedVariables false in
lemma eTwo_smul (hc : c ≠ 0) (hu : u ≠ 0) :
    eTwo (c • u) = (rot c).im • eOne u + (rot c).re • eTwo u := by
  unfold eTwo
  rw [horiz_rot hc, smul_comm I c, fderiv_n_smul hc, smul_smul, fderiv_n_horiz,
    Complex.I_mul_re, Complex.I_mul_im, Complex.conj_re, Complex.conj_im, neg_neg]
  rfl

/-! ### Dyad -/

lemma dyad_add (u : Q) (a b : V 3) : dyad u (a+b) = dyad u a + dyad u b := by
  simp only [dyad, dotProduct_add, Complex.ofReal_add]
  ring

lemma dyad_smul (u : Q) (s : ℝ) (a : V 3) : dyad u (s • a) = s • dyad u a := by
  simp only [dyad, dotProduct_smul, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
  ring

lemma dyad_n (hu : u ≠ 0) : dyad u (n u) = 0 := by
  simp [dyad, eOne_dot_n hu, eTwo_dot_n hu]

lemma dyad_eOne (hu : u ≠ 0) : dyad u (eOne u) = 1 / (Real.sqrt 2 : ℂ) := by
  simp [dyad, eOne_dot_eOne hu, eTwo_dot_eOne hu]

lemma dyad_eTwo (hu : u ≠ 0) : dyad u (eTwo u) = I / (Real.sqrt 2 : ℂ) := by
  simp [dyad, eOne_dot_eTwo hu, eTwo_dot_eTwo hu]

lemma dyad_n_cross (hu : u ≠ 0) (a : V 3) : dyad u (n u ⨯₃ a) = I * dyad u a := by
  have h : eOne u ⨯₃ n u = -eTwo u := by rw [← n_cross_eOne hu, cross_anticomm]
  unfold dyad
  rw [← triple_product_permutation, h, ← triple_product_permutation (u := a),
    eTwo_cross_n hu, dotProduct_neg, Complex.ofReal_neg,
    dotProduct_comm a, dotProduct_comm a]
  linear_combination -Complex.ofReal (eTwo u ⬝ᵥ a) / (Real.sqrt 2 : ℂ) * Complex.I_sq

lemma spin_dot (hu : u ≠ 0) (a b : V 3) :
    a ⬝ᵥ b = (n u ⬝ᵥ a)*(n u ⬝ᵥ b) + (eOne u ⬝ᵥ a)*(eOne u ⬝ᵥ b)
      + (eTwo u ⬝ᵥ a)*(eTwo u ⬝ᵥ b) := by
  conv_lhs => rw [← spin_basis hu a]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]

lemma spin_sqrt_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma dyad_metric (hu : u ≠ 0) (a b : V 3) :
    dyad u a * conj (dyad u b) + conj (dyad u a) * dyad u b =
    (a ⬝ᵥ b : ℝ) - Complex.ofReal (n u ⬝ᵥ a) * Complex.ofReal (n u ⬝ᵥ b) := by
  rw [spin_dot hu a b]
  simp only [dyad, map_div₀, Complex.conj_ofReal, map_add, map_mul, Complex.conj_I,
    Complex.ofReal_add, Complex.ofReal_mul]
  rw [div_mul_div_comm, div_mul_div_comm, ← sq, spin_sqrt_sq]
  linear_combination
    -Complex.ofReal (eTwo u ⬝ᵥ a) * Complex.ofReal (eTwo u ⬝ᵥ b) * Complex.I_sq

private def dotℂ : V 3 →L[ℝ] V 3 →L[ℝ] ℂ :=
  let D : V 3 →L[ℝ] V 3 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ))
  (ContinuousLinearMap.compL ℝ _ _ _ Complex.ofRealCLM).comp D

private lemma dotℂ_apply (a b : V 3) : dotℂ a b = Complex.ofReal (a ⬝ᵥ b) := rfl

lemma contDiffAt_dyad (hu : u ≠ 0) (a : V 3) :
    ContDiffAt ℝ m (Function.uncurry dyad) (u,a) := by
  have h₁ := (((dotℂ.contDiff.contDiffAt.comp u (contDiffAt_eOne (m := m) hu)).comp
    (u,a) contDiffAt_fst).clm_apply contDiffAt_snd)
  have h₂ := (((dotℂ.contDiff.contDiffAt.comp u (contDiffAt_eTwo (m := m) hu)).comp
    (u,a) contDiffAt_fst).clm_apply contDiffAt_snd)
  exact (h₁.add ((contDiffAt_const (c := I)).mul h₂)).div_const (Real.sqrt 2 : ℂ)

lemma ethBar_dot_n (hu : u ≠ 0) (a : V 3) :
    ethBar (fun u => Complex.ofReal (a ⬝ᵥ n u)) u = dyad u a := by
  unfold ethBar
  change ((fderiv ℝ (dotℂ a ∘ n) u) _ + I * (fderiv ℝ (dotℂ a ∘ n) u) _) / _ = _
  rw [((dotℂ a).hasFDerivAt.comp u (differentiableAt_n hu).hasFDerivAt).fderiv]
  change (dotℂ a (eOne u) + I * dotℂ a (eTwo u)) / _ = _
  rw [dotℂ_apply, dotℂ_apply, dotProduct_comm a, dotProduct_comm a]
  rfl

lemma eth_dot_n (hu : u ≠ 0) (a : V 3) :
    eth (fun u => Complex.ofReal (a ⬝ᵥ n u)) u = conj (dyad u a) := by
  rw [← ethBar_dot_n hu, ← eth_conj]
  simp only [Complex.conj_ofReal]

lemma spin_dyad (a : V 3) : Spin 1 (fun u => dyad u a) := by
  have h := (spinZero_n.comp (fun x => a ⬝ᵥ x)).ofReal
  exact h.ethBar.congr (fun _ hu => ethBar_dot_n hu a)

lemma dyad_smul_left (hc : c ≠ 0) (hu : u ≠ 0) (a : V 3) :
    dyad (c • u) a = rot c * dyad u a := by
  simpa only [zpow_one] using spin_dyad a c u hc hu

private def dyadPair (a : V 3) : V 3 × V 3 →L[ℝ] ℂ :=
  let d := dotℂ.flip a
  ((Real.sqrt 2 : ℂ)⁻¹) • (d.comp (.fst _ _ _) + I • d.comp (.snd _ _ _))

private lemma dyadPair_apply (a v w : V 3) :
    dyadPair a (v,w) =
      (Complex.ofReal (v ⬝ᵥ a) + I * Complex.ofReal (w ⬝ᵥ a)) / (Real.sqrt 2 : ℂ) := by
  rw [div_eq_inv_mul]
  rfl

lemma fderiv_dyad_horiz (hu : u ≠ 0) (a : V 3) (c : ℂ) :
    fderiv ℝ (fun u => dyad u a) u (c • horiz u) =
    -c * Complex.ofReal (a ⬝ᵥ n u) / (Real.sqrt 2 : ℂ) := by
  have h : (fun u => dyad u a) = dyadPair a ∘ (fun u => (eOne u,eTwo u)) :=
    funext (fun _ => (dyadPair_apply a _ _).symm)
  have d₁ := (contDiffAt_eOne hu).differentiableAt one_ne_zero
  have d₂ := (contDiffAt_eTwo hu).differentiableAt one_ne_zero
  rw [h, ((dyadPair a).hasFDerivAt.comp u (d₁.hasFDerivAt.prodMk d₂.hasFDerivAt)).fderiv]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, dyadPair_apply,
    fderiv_eOne_horiz hu, fderiv_eTwo_horiz hu, smul_dotProduct, smul_dotProduct,
    dotProduct_comm a]
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg]
  linear_combination
    - Complex.ofReal (n u ⬝ᵥ a) / (Real.sqrt 2 : ℂ) * Complex.re_add_im c

lemma eth_dyad (hu : u ≠ 0) (a : V 3) :
    eth (fun u => dyad u a) u = -Complex.ofReal (a ⬝ᵥ n u) := by
  unfold eth
  rw [fderiv_dyad_horiz hu, ← one_smul ℂ (horiz u), fderiv_dyad_horiz hu,
    ← mul_div_assoc, ← sub_div, div_div, ← sq, spin_sqrt_sq]
  linear_combination Complex.ofReal (a ⬝ᵥ n u)/2 * Complex.I_sq

lemma ethBar_dyad (hu : u ≠ 0) (a : V 3) :
    ethBar (fun u => dyad u a) u = 0 := by
  unfold ethBar
  rw [fderiv_dyad_horiz hu, ← one_smul ℂ (horiz u), fderiv_dyad_horiz hu,
    ← mul_div_assoc, ← add_div, div_div, ← sq, spin_sqrt_sq]
  linear_combination - Complex.ofReal (a ⬝ᵥ n u)/2 * Complex.I_sq

lemma dyad_neg (u : Q) (a : V 3) : dyad u (-a) = -dyad u a := by
  simpa using dyad_smul u (-1) a

/-! ### Axial field -/

lemma axial_eq (hu : u ≠ 0) (a : V 3) : axial a u = dyad u (a ⨯₃ n u) := by
  rw [← cross_anticomm, dyad_neg, dyad_n_cross hu, axial, neg_mul]

lemma spin_axial (a : V 3) : Spin 1 (axial a) := (spin_dyad a).const_mul _

lemma contDiffAt_axial_uncurry (hu : u ≠ 0) (a : V 3) :
    ContDiffAt ℝ m (Function.uncurry axial) (a,u) := by
  exact (contDiffAt_const (c := -I)).mul
    ((contDiffAt_dyad hu a).comp (f := Prod.swap) (a,u)
      (contDiffAt_snd.prodMk contDiffAt_fst))

lemma contDiffAt_axial (hu : u ≠ 0) (a : V 3) : ContDiffAt ℝ m (axial a) u :=
  (contDiffAt_axial_uncurry hu a).comp _ (contDiffAt_const.prodMk contDiffAt_id)

lemma eth_axial (hu : u ≠ 0) (a : V 3) :
    eth (axial a) u = I * Complex.ofReal (a ⬝ᵥ n u) := by
  unfold axial
  rw [eth_const_mul, eth_dyad hu, neg_mul_neg]

lemma ethBar_axial (hu : u ≠ 0) (a : V 3) : ethBar (axial a) u = 0 := by
  unfold axial
  rw [ethBar_const_mul, ethBar_dyad hu, mul_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
