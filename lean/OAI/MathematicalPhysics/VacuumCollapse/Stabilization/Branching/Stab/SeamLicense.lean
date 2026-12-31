module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Life.SeamLife
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Phi.Stack
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# License in families

This interface is separate from Life so as not to import Stack for Life users
who don't need it. It just provides licenses (approximate propagation and
localization of the linearization, including dependence of the slot response)
at any undetuned vertex under the Stack hypotheses.
-/

set_option autoImplicit false
public section

open SmoothBranching SmoothBranching.Stab

open SmoothBranching.Ultra

class Life.LicenseStackAPI [Cusp.Engine] [Tracks] : Prop where
  license {θ : Turf} {b : Budget} {B : Hy Box} {p : Hy Props}
    {τ : HC (Take θ)} {s : Hy (Finset ℕ)}
    (h : Phi.Stack b B p τ)
    (hs : Ev (s ⊆ B.axes))
    (off : Ev ((vertex s τ).k = 0)) :
    Life.License b (vertex s τ)

namespace Phi.Stack

export Life.LicenseStackAPI (license)
end Phi.Stack

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
