module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Thread.Thread
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Drum.TubeDrum

/-!
# Threading vector as a jet
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Drum

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

open SmoothBranching.Ultra

def thread (d : Drum) : Jet d.zone (V 4) :=
  Jet.of d.zone Thread.X fun z => Thread.contDiffAt_X (d.good.x_lt z.property)

@[simp] theorem thread_apply (d : Drum) [UIdx] (z : d.zone.Loc) :
    d.thread z = Thread.X z.val := rfl

theorem represents_thread (d : Drum) [UIdx] :
    Zone.Represents d.thread.run Thread.X :=
  ⟨fun z => Thread.contDiffAt_X (d.good.x_lt z.property), fun _ => rfl⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Drum
