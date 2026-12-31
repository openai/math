module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DeskMove
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-! # Filling a desk

See `Wires` for the construction. The solver's site setter is the
graft required for persistence; the tape recipe includes compact
primitives.
-/

set_option autoImplicit false

open SmoothBranching SmoothBranching.Stab

open Cal

public class DeskFill [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [DeskService] : Prop where
  desk {e : Env} {laser : Bool} {s : Console e.θ} :
    Latch e laser s → Page.Built e.θ s.tape →
    ∃ d : Desk e.θ, d.base = s ∧ d.Works ∧ d.recipe.Built d.base d.n ∧
      d.plant = s.graft ∧ (s.Stable → d.r = 0)

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
