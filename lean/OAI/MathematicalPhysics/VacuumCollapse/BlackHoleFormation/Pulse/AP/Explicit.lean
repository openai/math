module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemD
public import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSystemLinear
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinAngle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Helpers for checking explicit AP solutions

Used for both Schwarzschild (boosted) and Kerr (linear). To compute
curvature and Bianchi residuals we need only horizontal derivatives.
Here we set up the angular derivatives and automation to apply the
product rule in explicit formulas, leaving algebra for `apring`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Explicit

set_option autoImplicit false
public section

open AP.Extensions SmoothBranching SmoothBranching.Extensions
open scoped AP.Reg
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

open scoped _root_.ContDiff

@[ap_reg]
theorem cdVecCons {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {f : E → F} {g : E → Fin n → F} {x : E} {k : ℕ∞ω}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y => Matrix.vecCons (f y) (g y)) x := by
  refine contDiffAt_pi.mpr <| Fin.cases hf fun i => ?_
  exact contDiffAt_pi.mp hg i

variable {p : Pt}

private theorem angular {h : Q → ℂ} (hd : DifferentiableAt ℝ h p.u) :
    DifferentiableAt ℝ (fun z : Pt => h z.u) p ∧
      D 1 (fun z => h z.u) p = quad 0 (eth h p.u) (ethBar h p.u) 0 := by
  have H : HasFDerivAt (fun z : Pt => h z.u)
      ((fderiv ℝ h p.u).comp (ContinuousLinearMap.snd ℝ _ _)) p :=
    hd.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ (ℝ × ℝ) Q).hasFDerivAt
  refine ⟨H.differentiableAt, ?_⟩
  unfold D
  rw [H.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', dv, dw, map_zero,
    Complex.ofReal_one, one_mul]
  rfl

theorem D_dyad (hp : p.u ≠ 0) (a : V 3) :
    DifferentiableAt ℝ (fun z : Pt => dyad z.u a) p ∧
      D 1 (fun z => dyad z.u a) p = quad 0 (-↑(a ⬝ᵥ n p.u)) 0 0 := by
  have hd : ContDiffAt ℝ 1 (fun u => dyad u a) p.u :=
    (contDiffAt_dyad hp a).comp (f := fun u => (u, a)) p.u
      (contDiffAt_id.prodMk contDiffAt_const)
  simpa only [eth_dyad hp, ethBar_dyad hp] using angular (hd.differentiableAt one_ne_zero)

theorem D_dot (hp : p.u ≠ 0) (a : V 3) :
    DifferentiableAt ℝ (fun z : Pt => (↑(a ⬝ᵥ n z.u) : ℂ)) p ∧
      D 1 (fun z => ↑(a ⬝ᵥ n z.u)) p = quad 0 (conj (dyad p.u a)) (dyad p.u a) 0 := by
  have hd : ContDiffAt ℝ 1 (fun u => (↑(a ⬝ᵥ n u) : ℂ)) p.u :=
    (contDiffAt_const.dotProduct (contDiffAt_n hp)).ap_ofReal
  simpa only [eth_dot_n hp, ethBar_dot_n hp] using angular (hd.differentiableAt one_ne_zero)

variable {e : ℝ}

theorem D_dite {c : Prop} [Decidable c] (f : Pt → c → ℂ) (g : Pt → ¬c → ℂ) :
    D e (fun r => dite c (f r) (g r)) p =
      if h : c then D e (f · h) p else D e (g · h) p := by split <;> simp [*]

theorem D_quad (a b c d : Pt → ℂ) (j) :
    D e (fun r => quad (a r) (b r) (c r) (d r) j) p =
      quad (D e a p) (D e b p) (D e c p) (D e d p) j := by fin_cases j <;> rfl

theorem D_vec (a b c d z : Pt → ℂ) (j) :
    D e (fun r => ![a r, b r, c r, d r, z r] j) p =
      ![D e a p, D e b p, D e c p, D e d p, D e z p] j := by fin_cases j <;> rfl

theorem mk_q (a b c t q ψ) : (State.mk a b c t q ψ).q =
    quad ((q 0).re : ℂ) (q 1) (conj (q 1)) 0 := rfl

theorem diff_w : DifferentiableAt ℝ (fun r : Pt => (r.w : ℂ)) p :=
  (Complex.ofRealCLM.comp Pt.wL).differentiableAt

/--
Expand D in explicit solutions. Pass simp lemmas to unfold the
solution, differentiability and D for each atom (except w) or nonpolynomial
operation. We lift pointwise rules with `funext` so they work on
whole rows; specialize differentiability rules for speed.
-/
scoped macro &"ap_D" " [" hs:term,* "]" : tactic =>
  `(tactic| simp (maxDischargeDepth := 20) only [
    nab, State.mk_a, State.mk_b, State.mk_c, State.mk_t, mk_q, State.ψ, State.mk_psi,
    y, quad_0, quad_1, quad_3, Complex.re_eq_add_conj,
    div_eq_mul_inv, ← inv_pow, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_one,
    Pi.zero_apply, zero_mul, mul_zero, one_mul, mul_one, neg_zero, zero_add, add_zero,
    D_quad, D_vec, D_dite, D_w,
    funext (D_add _ _), funext (D_sub _ _), funext (D_mul _ _), funext D_neg,
    funext (D_conj _), funext (D_pow _ _), D_const,
    DifferentiableAt.ap_conj, diff_w,
    DifferentiableAt.fun_add (𝕜 := ℝ) (E := Pt) (F := ℂ),
    DifferentiableAt.fun_sub (𝕜 := ℝ) (E := Pt) (F := ℂ),
    DifferentiableAt.fun_mul (𝕜 := ℝ) (E := Pt) (𝔸 := ℂ),
    DifferentiableAt.fun_neg (𝕜 := ℝ) (E := Pt) (F := ℂ),
    DifferentiableAt.fun_pow (𝕜 := ℝ) (E := Pt) (𝔸 := ℂ),
    differentiableAt_const (𝕜 := ℝ) (E := Pt) (F := ℂ), $[$hs:term],*])

/-- Tell `apring` about small natural casts (can be seen as atoms
when not syntactic numerals, e.g. from nab indices). -/
theorem casts :
    ((↑(0 : ℕ) : ℝ), (↑(1 : ℕ) : ℝ), (↑(2 : ℕ) : ℝ),
      (↑(3 : ℕ) : ℝ), (↑(4 : ℕ) : ℝ)) = (0, 1, 2, 3, 4) := by norm_num

/-- Hint for checking equivariance with `apring` and irreducible `rot`:
negative powers of rot can reduce to positive powers of its conjugate. -/
theorem unit {d : ℂ} (hd : d ≠ 0) :
    ((Complex.normSq (rot d))⁻¹, (Complex.normSq (rot d ^ 2))⁻¹) = (1, 1) := by
  simp [Complex.normSq_eq_norm_sq, norm_rot hd]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Explicit
