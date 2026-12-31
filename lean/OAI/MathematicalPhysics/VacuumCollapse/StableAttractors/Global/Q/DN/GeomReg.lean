module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.GeomAPI

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Geom

-- internal

/-!
# Regularity supplement to GeomAPI

Smooth dependence of `metric` on both shell point and state, even against
nonunit radial variations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN

set_option autoImplicit false

public section
noncomputable section

theorem metric_reg (x : Shell) (s : State)
    (hx : x.1.1 < 0) (h : ‖x.2‖ = 1) (hd : 0 < det s) :
    CAt ⊤ (fun p : Shell × State => metric p.1 p.2) (x, s) := /-impl-/
  Geom.Here.metric_reg ⟨hx, h⟩ hd

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN
