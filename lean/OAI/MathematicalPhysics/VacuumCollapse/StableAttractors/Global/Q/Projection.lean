module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.QCoords
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Shell

/-!
# Projection of the spin-frame shell to far coordinates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Projection, sending u,y,g to rectangular coordinates (uy, (-u)theta(g)). -/
def project (x : Shell) : X 4 := projectBasic x.1.1 x.1.2 (theta x.2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q
