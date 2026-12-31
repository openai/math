module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeReference
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Deform
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

/-!
# Porting a wedge to nearby frames

Convenient stability under the `Nudge` hypotheses of the deformation argument.
In particular the design and post-horizon cut can both remain fixed.
-/

set_option autoImplicit false

@[expose] public section

section
namespace Wedge
open SmoothBranching SmoothBranching.Wedge

open Branching.Stab SmoothBranching.Stab SmoothBranching.Ultra

class PortableAPI [Tracks] [Stage] : Prop where
  port {e : Cal.Env} {s : Show e.θ} (hs : Rendered e false s) {M : Mold} (h : M.Built s.ref)
    {σ : Hy (Show e.θ)} (hσ : Port.Nudge e s σ) (hfix : Ev (σ.P = s.P ∧ σ.rates = s.rates)) :
    Ev (M.Built σ.ref)

end Wedge
end

namespace Stab.Stage.Rendered
open SmoothBranching SmoothBranching.Stab
export Wedge.PortableAPI (port)
end Stab.Stage.Rendered

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
