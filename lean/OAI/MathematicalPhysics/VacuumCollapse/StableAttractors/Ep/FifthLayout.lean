module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitSyntax
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusLayout -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendLayout

-- internal

/-!
# Installed layout

These objects are downstream of all circuit *design* (up to reserved
equipment), but upstream of placement/tuning, semantic estimates and
programming. In particular the implementation of `layout` imports
the layout builders. Avoiding cycles: the definitions (not correctness
proofs) of all builders it uses must not import this file, even privately!
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

/-- Layout of resonant equipment at each repeated epoch. -/
def layout [Epoch] : ℋ Fifth.Layout := /-impl-/
  busLayout + senderLayout

@[expose] def board [Epoch] : ℋ Board := layout.board

@[expose] def optic [Epoch] : ℋ Optic := layout.optic

@[expose] def book [Epoch] : ℋ Far.Book := layout.book

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
