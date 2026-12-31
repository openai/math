module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchCanvasEmpty

/-!
# Killing fields in launch coordinates

Ten physical Killing fields, in compact form, determined by their values
on just a single time slice of the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV

set_option autoImplicit false
@[expose] public section

open scoped Real ContDiff

class CanvasAPI : Prop where
  killing :
    ∃ Y : V 10 →ₗ[ℝ] (V 4 → V 4), ∃ L : V 10 → V 4 → ℝ,
      (∀ b p, rad (sp p) < π →
        ContDiffAt ℝ ∞ (Y b) p ∧
        ContDiffAt ℝ ∞ (L b) p ∧
        lie Canvas.emptyMetric (Y b) p = (2 * L b p) • Canvas.emptyMetric p ∧
        fderiv ℝ (Canvas.factor 1) p (Y b p) = L b p * Canvas.factor 1 p) ∧
      ∀ b, (∀ p, p 0 = 0 → rad (sp p) = π / 2 → Y b p = 0) → b = 0

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV
