module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CartanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Raw

/-!
# Linearization about Schwarzschild: model fields
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model

set_option autoImplicit false
noncomputable section
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open SmoothBranching.CEFE

@[expose] public section
open SmoothBranching

/-- Killing connection coefficients of Schwarzschild. -/
def K (z : V 4) : Fin 4 → (TAlg →L[ℝ] TAlg) := kconn (raw 0 z)

/-- Linearized Kerr solutions: connection variation. -/
def derA (z : V 4) : V 4 →L[ℝ] Frm TAlg := fderiv ℝ (fun p => (raw p z).A) 0

/-- Linearized Kerr solutions: Weyl curvature variation, using the internal-frame convention. -/
def derW (z : V 4) : V 4 →L[ℝ] Two LorAlg := fderiv ℝ (fun p => weyl (raw p z)) 0

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model
