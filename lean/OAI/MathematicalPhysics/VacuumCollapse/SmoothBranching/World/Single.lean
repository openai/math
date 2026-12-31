module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.FinishAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldSignalStrip

/-!
# Single workspace interfaces

These allow reusing the finish argument also for a solution considered at
a lower regularity order, e.g. with a different exterior than that of the
full launch sequence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World

set_option autoImplicit false

public section

open Filter

/-- On a launch with passage, eventually we can use any supplied workspace
with placement for *that launch member* and get to the SolvedA setting at
the order specified for this workspace. -/
class SolverA [Run] [Chambers] [Closed.Passage] : Prop where
  solver : ∀ᶠ n in atTop, ∀ {r}, 2 ≤ r → r ≤ Run.r →
    ∀ {w : Workspace} {F : Sky w.N} {s : Strip w.N},
      w.ReadyA r (Run.d n) (Chambers.gi n) (Closed.Passage.repaired n)
        (Closed.Passage.h n) F s →
      w.SolvedA r (Run.d n) (Chambers.gi n) (Chambers.ge n) (Closed.Passage.repaired n)
        (Closed.Passage.h n) F s

/-- Single-workspace route from SolvedA to WinsA (after supplying emitter
hypotheses and the signal tests). -/
class FinishOne : Prop where
  win {w : Workspace} {r d gi ge rp G F s} {p : Emitter.Profile}
      (sol : w.SolvedA r d gi ge rp G F s)
      (domain : p.D = disk)
      (emission : Emitter.EngineI p gi true)
      (chat : Chatter gi ge p.P p.x G.toRadGraph) :
    w.WinsA r d gi ge rp G F s p

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World
