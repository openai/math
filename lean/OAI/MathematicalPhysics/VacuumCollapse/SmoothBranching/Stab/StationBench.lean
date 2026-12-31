module

/-!
# Abstract type of stations

This keeps downstream code from depending on the full construction type. Project observations on
`Station` via further classes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

@[expose] public section

class Bench where
  Station : Type
  nonempty : Nonempty Station

export Bench (Station)

attribute [instance] Bench.nonempty

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
