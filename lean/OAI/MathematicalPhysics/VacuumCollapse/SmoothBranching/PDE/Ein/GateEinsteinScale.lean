module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.Defs
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc

/-!
# Homogeneity of the local gauge reduction

The gauge and wave residual do not depend on the (constant) unit of length
(Ha2). This file records exact identities. Main results: `C_smul`, `F_smul`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein

set_option autoImplicit false

public section
noncomputable section

open scoped Extensions.Matrix

open Matrix
open scoped Matrix.Norms.Elementwise

sb_fix_matrix

variable {c : ℝ} (hc : 0 < c)
include hc

section
variable (s : Settings) (ds : Fin 4 → Settings) (g : Mat 4 4) (dg : Fin 4 → Mat 4 4)

theorem mat_inv_smul :
    (c • g)⁻¹ = c⁻¹ • g⁻¹ := by
  let := invertibleOfNonzero hc.ne'
  have he : c • g = (c • (1 : Mat 4 4)) * g := by rw [smul_mul_assoc, one_mul]
  rw [he, Matrix.mul_inv_rev, Matrix.inv_smul, invOf_eq_inv, inv_one,
    mul_smul_comm, mul_one]
  rw [Matrix.det_one]; exact isUnit_one

theorem damping_smul : damping s (c • g) = c⁻¹ • damping s g := by
  rw [damping, damping, det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_of_pos hc,
    show c ^ 4 = (c ^ 2) ^ 2 from pow_mul c 2 2, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le,
    mul_inv, mul_smul]

theorem contractGamma_smul (γ : Fin 4 → Mat 4 4) :
    contractGamma (c • g) γ = c⁻¹ • contractGamma g γ := by
  funext i
  simp only [contractGamma, mat_inv_smul hc, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    mul_assoc, Finset.mul_sum]

theorem gaugeBase_smul : gaugeBase s (c • g) = gaugeBase s g := by
  rw [gaugeBase, gaugeBase, contractGamma_smul hc, damping_smul hc, ← smul_add, smul_mulVec,
    mulVec_smul, smul_inv_smul₀ hc.ne']

private lemma pair (a b : ℝ) : (c⁻¹ * a) * (c * b) = a * b := by
  rw [mul_mul_mul_comm, inv_mul_cancel₀ hc.ne', one_mul]

theorem gaugePrincipal_smul :
    gaugePrincipal (c • g) (c • dg) = gaugePrincipal g dg := by
  funext i
  simp only [gaugePrincipal, mat_inv_smul hc, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    mul_div_assoc, ← mul_sub, pair hc]

theorem gauge_smul : gauge s (c • g) (c • dg) = gauge s g dg := by
  rw [gauge, gauge, gaugePrincipal_smul hc, gaugeBase_smul hc]

theorem gamma_smul : gamma (c • g) (c • dg) = gamma g dg := by
  funext k
  simp only [gamma, mat_inv_smul hc, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    ← mul_add, ← mul_sub, pair hc]

theorem feedCol_smul : feedCol s (c • g) = feedCol s g := by
  have pair' (a b : ℝ) : (c * a) * (c⁻¹ * b) = a * b := by
    rw [mul_comm, pair hc, mul_comm]
  funext k
  have h : (c • g) *ᵥ (c⁻¹ • damping s g) = g *ᵥ damping s g := by
    rw [smul_mulVec, mulVec_smul, smul_inv_smul₀ hc.ne']
  simp only [feedCol, damping_smul hc, h, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, pair']

theorem feed_smul : feed s (c • g) = feed s g := by
  funext v
  rw [feed, feed, feedCol_smul hc]

omit hc in
private lemma tangent {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃L[ℝ] E) (φ ψ : E → F) (h : ∀ x, ψ (L x) = φ x) (x v : E) :
    fderiv ℝ ψ (L x) (L v) = fderiv ℝ φ x v := by
  rw [← show ψ ∘ L = φ from funext h, L.comp_right_fderiv]
  rfl

private def rescale (h : 0 < c) : Mat 4 4 ≃L[ℝ] Mat 4 4 :=
  Units.mk0 c h.ne' • ContinuousLinearEquiv.refl ℝ _

theorem ricLow_smul : ricLow (c • g) (c • dg) = ricLow g dg := by
  rw [ricLow, ricLow, gamma_smul hc]
  apply congrArg
  funext i
  exact tangent (rescale hc) (fun z => gamma z dg) (fun z => gamma z (c • dg))
    (fun z => gamma_smul hc z dg) g (dg i)

theorem dGaugeLow_smul :
    dGaugeLow s ds (c • g) (c • dg) = dGaugeLow s ds g dg := by
  funext i
  exact tangent ((ContinuousLinearEquiv.refl ℝ Settings).prodCongr (rescale hc))
    (fun z => gauge z.1 z.2 dg) (fun z => gauge z.1 z.2 (c • dg))
    (fun z => gauge_smul hc z.1 z.2 dg) (s, g) (ds i, dg i)

theorem P_smul : P s ds (c • g) (c • dg) = P s ds g dg := by
  rw [P, P, ricLow_smul hc, dGaugeLow_smul hc, gauge_smul hc, feed_smul hc]

end

variable (S : V 4 → Settings) (g : V 4 → Mat 4 4)

theorem C_smul : C S (fun x => c • g x) = C S g := by
  funext x
  rw [C, grad_const_smul, gauge_smul hc]
  rfl

theorem F_smul : F S (fun x => c • g x) = F S g := by
  funext x
  rw [F, F, grad_const_smul, P_smul hc, wavePrincipal_const_smul, mat_inv_smul hc]
  have h (q : ℝ) (v : Mat 4 4) : c • (c⁻¹ • q) • v = q • v := by
    rw [← smul_assoc, smul_inv_smul₀ hc.ne']
  simp only [wavePrincipal, Finset.smul_sum, Matrix.smul_apply, h]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein
