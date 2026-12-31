module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitAccuracy
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitWireOn
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensMatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryDistrict
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Completion

-- internal

/-!
# Phase planes for long-chain estimates
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] section

variable [Epoch]

/-- Consistent phase planes along the tuned wire, including at gate slices. -/
structure TxMatch (p : ℋ Port) (P : ℋ Wire.Plan) : Prop where
  matched : Wire.Matched (txWire tuned.1 p) (ER.tensor g0) stationI P
  start : Ev (P.ctr 0 = txPose p 0 0)
  stop : Ev (P.ctr (txWire tuned.1 p).n = txOutPose p 0 0)
  pl_start : Ev (P.pl 0 = fderiv ℝ (txPose p 0) 0)
  pl_stop : Ev (P.pl (txWire tuned.1 p).n = fderiv ℝ (txOutPose p 0) 0)

class TxMatches : Prop where
  exists_plan {p : ℋ Port} : Ev (board.IsWire p) → ∃ P, TxMatch p P

end

theorem txMatches : Usually TxMatches := /-impl-/
  Transmit.matchResult.mono fun h => ⟨by
    intro p hp
    obtain ⟨P, a, b, c, d, e⟩ := h p hp
    exact ⟨P, a, b, c, d, e⟩⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
