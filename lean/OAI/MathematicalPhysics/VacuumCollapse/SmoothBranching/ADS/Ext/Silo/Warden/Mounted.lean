module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Smooth metric representatives

Common properties required of raw fields reconstructible at
checkpoints. The exact real period will in particular allow global
control in time.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open Ultra
open scoped Matrix.Norms.Elementwise ContDiff

variable [Zoom]

/-- Smooth checkpoint realization. -/
structure Mounted (g : Cloth K) (G : Hy (Cloth ℝ)) (f : Hy ℝ) : Prop where
  models : Models g G
  tame : TameZ G (Set.univ : Set (Fin 4 → K))
  smooth : Ev (ContDiff ℝ ∞ (G : Cloth ℝ))
  symm : Ev (∀ x, (G x).IsSymm)
  time : Ev (∀ x, G (Ax.shiftT (2 * Real.pi / f) x) = G x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden
