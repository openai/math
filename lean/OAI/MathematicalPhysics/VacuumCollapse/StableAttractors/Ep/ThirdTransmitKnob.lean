module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX

/-! Hyperfinite knob space for tuning optical transmissions. -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

/-- Pad with dummy coordinates so the knob space can be declared
independently of all layout details. -/
def txRank [Epoch] [Cur] : ℕ := ⌈K.val⌉₊

abbrev TxKnob [Epoch] [Cur] := X txRank

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
