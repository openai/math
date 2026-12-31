module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Twin.Color
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint.Core

/-!
# Reference deck tie

Pre-Run contract for the two-color criterion at the gate.
This depends only on the station and reference deck. In particular,
we'll be able to fix the cut-splitting witnesses before starting a Run.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Twin

set_option autoImplicit false
noncomputable section

open SmoothBranching

open SmoothBranching.Middle

/-- Bicoloring criterion at the reference gate. -/
public class Both [BaseStation] [Deck] : Prop where
  colors : ∃ C, Bicolor Deck.ref.last Paint.refGate C

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Twin
