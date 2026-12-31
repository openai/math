module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayout
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.SecondFoundryGate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitKnob
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTuneSill

/-!
# Tuning parameters

Through the construction up to the tuning step we work with a family
of parameters `Ep.Knob`. These range over the unit ball.
See Kit, Thread.3.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

variable [Epoch]

abbrev GateAddr [Cur] := {a // a ∈ board.gates}

/-- Curvature controls. -/
abbrev ReadKnob [Cur] := GateAddr → X (Gate.rank gateD)

/-- Total knob space, optical then curvature. -/
abbrev Knob [Cur] := TxKnob × ReadKnob

/-- Unit of gate message variations. -/
def readGain : ℋ ℝ := H.val ^ (-0.65 : ℝ)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
