module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.CRSeal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Basin

/-!
# Nominal geometry for stress transport

Hypotheses controlling curvature, in conjunction with the speed bounds
on routes in `Basin`. The fourth derivative bound is for uniform control
of path kernels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section

open scoped Extensions.Matrix

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

structure NomCap [Respond] (h a θ : ℝ) (g : FieldM) : Prop where
  safe : ∃ Λ S H, Safe h a Λ S H ∧ g = cr h a Λ S H
  hess : ∀ x ∈ sourceAnn,
    ‖iteratedFDeriv ℝ 2 g x‖ ≤ h ^ (-0.1 : ℝ)
  outer : ∀ x ∈ sourceAnn, Real.sqrt h / 2 ≤ radius h x →
    ‖iteratedFDeriv ℝ 2 g x‖ ≤ |Real.log h| ^ (0.1 : ℝ)
  higher : ∀ x ∈ sourceAnn, ∀ k ∈ Set.Icc 3 4,
    ‖iteratedFDeriv ℝ k g x‖ ≤ θ⁻¹

/-- Loss exponent, with generous slack. -/
def tieLoss : ℕ := 10 ^ 6

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
