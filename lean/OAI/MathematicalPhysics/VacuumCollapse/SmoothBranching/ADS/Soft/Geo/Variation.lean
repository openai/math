module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIStage

/-!
# Variations through geometric phases

Some special Jacobi fields (and approximate ones) are conveniently
provided as variations through actual phases. This lets one differentiate
the action directly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action

/-- An infinitesimal variation of a phase supplied by actual paths.
`r` is the slope of the residual at this point. -/
structure Variation (base : ESU → Phase) (path : ℝ → ESU → Phase)
    (v : ESU → Phase) (p : ESU) (r : Res) : Prop where
  smooth : CmAt (line ×ᵐ ESU) ∞ (fun q => path q.1 q.2) (0, p)
  zero : path 0 =ᶠ[𝓝 p] base
  derives : ∀ᶠ y in 𝓝 p, HasDerivAt (fun t => path t y) (v y) 0
  good : ∀ᶠ q : ℝ × ESU in 𝓝 (0, p), (path q.1 q.2).Good q.2 ∧ (path q.1 q.2).c = 0
  wall : ∀ᶠ q : ℝ × ESU in 𝓝 (0, p), ESU.z q.2 = 0 → Edge q.2 (path q.1 q.2 - base q.2)
  slope : HasDerivAt (fun t => residual (path t) p) r 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo
