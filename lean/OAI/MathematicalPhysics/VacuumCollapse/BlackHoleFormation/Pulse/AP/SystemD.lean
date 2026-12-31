module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemBasic
public import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! # Basic horizontal derivative calculus -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

open Complex (I)
open Filter Topology

/-- Horizontal restriction of a differential. -/
def Drow (e : ℝ) (u : Q) (d : Pt →L[ℝ] ℂ) : Row :=
  let a := d (0, horiz u)
  let b := I * d (0, I • horiz u)
  quad (d dv) (e * ((a - b) / (Real.sqrt 2 : ℂ)))
    (e * ((a + b) / (Real.sqrt 2 : ℂ))) (d dw)

theorem D_Drow (e f p) :
    D e f p = Drow e p.u (fderiv ℝ f p) := rfl

theorem D_0 (e f p) : D e f p 0 = fderiv ℝ f p dv := rfl
theorem D_3 (e f p) : D e f p 3 = fderiv ℝ f p dw := rfl

section
variable (e : ℝ) (u : Q) (d d' : Pt →L[ℝ] ℂ)

@[elab_as_elim] theorem quadCases {P : Fin 4 → Prop} (i)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem Drow_add : Drow e u (d + d') = Drow e u d + Drow e u d' := by
  ext i : 1
  cases i using quadCases
  · rfl
  · simp only [Pi.add_apply, Drow, quad_1, add_apply]
    rw [mul_add I, add_sub_add_comm, add_div, mul_add]
  · simp only [Pi.add_apply, Drow, quad_2, add_apply]
    rw [mul_add I, add_add_add_comm, add_div, mul_add]
  · rfl

theorem Drow_smul (c : ℂ) :
    Drow e u (c • d) = c • Drow e u d := by
  ext i : 1
  cases i using quadCases
  · rfl
  · simp only [Drow, quad_1, Pi.smul_apply, smul_apply, smul_eq_mul]
    rw [mul_left_comm I, ← mul_sub, mul_div_assoc, mul_left_comm]
  · simp only [Drow, quad_2, Pi.smul_apply, smul_apply, smul_eq_mul]
    rw [mul_left_comm I, ← mul_add, mul_div_assoc, mul_left_comm]
  · rfl

theorem Drow_neg : Drow e u (-d) = -Drow e u d := by
  simpa only [neg_one_smul] using Drow_smul e u d (-1)

theorem Drow_zero : Drow e u 0 = 0 := by
  simpa only [zero_smul] using Drow_smul e u 0 0

end

variable {e : ℝ} {f g : Pt → ℂ} {p : Pt}

theorem D_congr (h : f =ᶠ[𝓝 p] g) : D e f p = D e g p := by
  rw [D_Drow, D_Drow, h.fderiv_eq]

theorem D_const (e : ℝ) (c : ℂ) (p) : D e (fun _ => c) p = 0 := by
  rw [D_Drow, fderiv_fun_const, Pi.zero_apply, Drow_zero]

theorem D_neg (i) : D e (fun r => -f r) p i = -D e f p i := by
  rw [D_Drow, fderiv_fun_neg, Drow_neg]; rfl

theorem D_add (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (i) :
    D e (fun r => f r + g r) p i = D e f p i + D e g p i := by
  rw [D_Drow, fderiv_fun_add hf hg, Drow_add]; rfl

theorem D_sub (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (i) :
    D e (fun r => f r - g r) p i = D e f p i - D e g p i := by
  simp only [sub_eq_add_neg]
  rw [D_add hf hg.fun_neg, D_neg]

theorem D_const_mul (c : ℂ) (hf : DifferentiableAt ℝ f p) (i) :
    D e (fun r => c * f r) p i = c * D e f p i := by
  rw [D_Drow, fderiv_const_mul hf, Drow_smul]; rfl

theorem D_mul_const (hf : DifferentiableAt ℝ f p) (c : ℂ) (i) :
    D e (fun r => f r * c) p i = D e f p i * c := by
  simp_rw [mul_comm _ c]
  exact D_const_mul c hf i

theorem D_mul (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (i) :
    D e (fun r => f r * g r) p i = D e f p i * g p + f p * D e g p i := by
  rw [D_Drow, fderiv_fun_mul hf hg, Drow_add, Drow_smul, Drow_smul,
    mul_comm _ (g p), add_comm (g p * _)]
  rfl

theorem D_pow (hf : DifferentiableAt ℝ f p) (n : ℕ) (i) :
    D e (fun r => f r ^ n) p i = n * f p ^ (n - 1) * D e f p i := by
  rw [D_Drow, fderiv_fun_pow _ hf, nsmul_eq_mul, Drow_smul]; rfl

theorem D_inv (hf : DifferentiableAt ℝ f p) (hn : f p ≠ 0) (i) :
    D e (fun r => (f r)⁻¹) p i = -D e f p i / (f p) ^ 2 := by
  have hz : D e (fun r => f r * (f r)⁻¹) p = 0 :=
    (D_congr ((hf.continuousAt.eventually_ne hn).mono (fun _ h => mul_inv_cancel₀ h))).trans
      (D_const _ 1 _)
  have hz' := congrFun hz i
  rw [D_mul hf (hf.fun_inv hn), Pi.zero_apply, add_comm, add_eq_zero_iff_eq_neg] at hz'
  apply (eq_div_iff (pow_ne_zero 2 hn)).mpr
  rw [pow_two, ← mul_assoc, mul_comm _ (f p), ← mul_assoc, hz', neg_mul, inv_mul_cancel_right₀ hn]

theorem D_div (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (hn : g p ≠ 0) (i) :
    D e (fun r => f r / g r) p i =
      (D e f p i * g p - f p * D e g p i) / (g p) ^ 2 := by
  simp_rw [div_eq_mul_inv (f _) (g _)]
  rw [D_mul hf (hg.fun_inv hn), D_inv hg hn, sub_div]
  rw [← mul_div_assoc, mul_neg, neg_div, ← sub_eq_add_neg]
  congr 1
  rw [← div_eq_mul_inv, pow_two, mul_div_mul_right _ _ hn]

theorem D_conj (hf : DifferentiableAt ℝ f p) (i) :
    D e (fun r => conj (f r)) p i = conj (D e f p (flip i)) := by
  have h v : fderiv ℝ (fun r => conj (f r)) p v = conj (fderiv ℝ f p v) := by
    exact DFunLike.congr_fun
      (Complex.conjCLE.hasFDerivAt.comp p hf.hasFDerivAt).fderiv v
  cases i using quadCases <;> simp [D, h, sub_eq_add_neg]

theorem rc_D_ofReal {f : Pt → ℝ} (hf : DifferentiableAt ℝ f p) :
    rc (D e (fun r => (f r : ℂ)) p) = D e (fun r => (f r : ℂ)) p := by
  have hd := Complex.ofRealCLM.differentiableAt.comp p hf
  change DifferentiableAt ℝ (fun r => (f r : ℂ)) p at hd
  ext i : 1
  rw [rc_apply, ← D_conj hd]; simp

namespace Pt

def vL : Pt →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ _ _)
def wL : Pt →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ _ _)

@[simp] theorem vL_apply (p) : vL p = p.v := rfl
@[simp] theorem wL_apply (p) : wL p = p.w := rfl

end Pt

theorem D_v (e p) : D e (fun r => (r.v : ℂ)) p = basis 0 := by
  have h (x : Pt) : fderiv ℝ (fun r : Pt => (r.v : ℂ)) p x = x.v :=
    DFunLike.congr_fun ((Complex.ofRealCLM.comp Pt.vL).hasFDerivAt (x := p)).fderiv x
  ext i : 1
  cases i using quadCases <;> simp [D, h, Pt.v, dv, dw, basis_apply]

theorem D_w (e p) : D e (fun r => (r.w : ℂ)) p = X := by
  have h (x : Pt) : fderiv ℝ (fun r : Pt => (r.w : ℂ)) p x = x.w :=
    DFunLike.congr_fun ((Complex.ofRealCLM.comp Pt.wL).hasFDerivAt (x := p)).fderiv x
  ext i : 1
  cases i using quadCases <;> simp [D, h, Pt.w, dv, dw]

private theorem angular (hf : DifferentiableAt ℝ f p) (v : Q) :
    fderiv ℝ (fun u => f (p.1, u)) p.u v = fderiv ℝ f p (0, v) :=
  DFunLike.congr_fun
    (hf.hasFDerivAt.comp p.u (f := Prod.mk p.1) (hasFDerivAt_prodMk_right p.1 p.u)).fderiv v

theorem D_1 (hf : DifferentiableAt ℝ f p) :
    D e f p 1 = e * eth (fun u => f (p.1, u)) p.u := by
  rw [eth, angular hf, angular hf]; rfl

theorem D_2 (hf : DifferentiableAt ℝ f p) :
    D e f p 2 = e * ethBar (fun u => f (p.1, u)) p.u := by
  rw [ethBar, angular hf, angular hf]; rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
