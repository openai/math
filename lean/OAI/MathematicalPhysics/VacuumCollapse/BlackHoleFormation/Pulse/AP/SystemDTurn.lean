module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemD
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinBasic

/-! # Rotation of spin-frame derivatives -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

open Complex (I)
namespace Pt

def turnL (d : ℂ) : Pt →L[ℝ] Pt :=
  (ContinuousLinearMap.fst ℝ _ _).prod (d • ContinuousLinearMap.snd ℝ _ _)

@[simp] theorem turnL_apply (d p) : turnL d p = p.turn d := rfl

def turnEquiv {d : ℂ} (hd : d ≠ 0) : Pt ≃L[ℝ] Pt :=
  .equivOfInverse (turnL d) (turnL d⁻¹) (fun p => turn_inv_turn p hd) (fun p => turn_turn_inv p hd)

@[simp] theorem turn_dv (d) : dv.turn d = dv := Prod.ext rfl (smul_zero _)
@[simp] theorem turn_dw (d) : dw.turn d = dw := Prod.ext rfl (smul_zero _)
end Pt

private theorem cr_smul_bar (d : Q →L[ℝ] ℂ) (a : ℂ) (v : Q) :
    d (a • v) + I * d (I • a • v) = conj a * (d v + I * d (I • v)) := by
  apply (starRingEnd ℂ).injective
  simp only [map_add, map_mul, Complex.conj_I, starRingEnd_self_apply, neg_mul, ← sub_eq_add_neg]
  exact cr_smul (Complex.conjCLE.toContinuousLinearMap.comp d) a v

theorem fderiv_comp_turn {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : Pt → G) {d : ℂ} (hd : d ≠ 0) (p v : Pt) :
    fderiv ℝ (fun q => f (q.turn d)) p v = fderiv ℝ f (p.turn d) (v.turn d) :=
  DFunLike.congr_fun ((Pt.turnEquiv hd).comp_right_fderiv (f := f) (x := p)) v

/-- No differentiability needed: the default derivative also transforms. -/
theorem D_turn (d : ℂ) (hd : d ≠ 0) (e : ℝ) (f : Pt → ℂ) (p : Pt) (i) :
    D e f (p.turn d) i = rot d ^ wt i * D e (fun q => f (q.turn d)) p i := by
  let L := (fderiv ℝ (fun q => f (q.turn d)) p).comp (ContinuousLinearMap.inr ℝ _ _)
  have hs u : fderiv ℝ f (p.turn d) (0, d • u) = L u :=
    (fderiv_comp_turn f hd p (0, u)).symm
  have hh : horiz (p.turn d).u = d • (rot d)⁻¹ • horiz p.u := by
    rw [Pt.turn_u, horiz_smul, smul_smul, rot, inv_div, mul_div_cancel₀ _ hd]
  cases i using quadCases
  · rw [D_0, D_0, fderiv_comp_turn f hd, Pt.turn_dv]
    simp [wt]
  · simp only [D, quad_1, wt]
    rw [hh, smul_comm I d, hs, hs, cr_smul, mul_div_assoc, mul_left_comm,
      zpow_neg, zpow_one]
    rfl
  · simp only [D, quad_2, wt]
    rw [hh, smul_comm I d, hs, hs, cr_smul_bar, mul_div_assoc, mul_left_comm,
      map_inv₀, conj_rot, inv_inv, zpow_one]
    rfl
  · rw [D_3, D_3, fderiv_comp_turn f hd, Pt.turn_dw]
    simp [wt]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
