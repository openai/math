module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Car
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Enclosed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Deck

/-!
# From the decked cores to the physical diamond

End extension step; cf. PRS V and VI.A.2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G

set_option autoImplicit false

@[expose] public section

open TopologicalSpace

class CabinetAPI : Prop where
  build {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
      {r : Raw X} {T : ℝ} {u : BoxSet X} :
    r.Ready T → u.Ready r T →
    ∃ (a : Car X) (t : Thread X),
      a.Adjust r T ∧ t.Ready a r ∧ Gauge.Enclosed a.R r.regular t.g a.cap t.psi

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G
