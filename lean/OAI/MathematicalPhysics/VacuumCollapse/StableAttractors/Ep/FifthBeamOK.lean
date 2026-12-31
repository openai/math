module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSceneSpec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowBook -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthRaysGoodDelivery -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsTunedDefs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.PDEKit

-- internal

/-!
# Setup for Beam theorems

See `OKAPI` for assembly of the hypotheses. Some are only needed by
the implementation and tucked behind `BeamConditions`, keeping this
interface lightweight. Accessors in `Facts`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
public section
noncomputable section

-- begin internal

private structure BeamRequirements [Epoch] : Prop where
  rim : Rims
  book : LowBook
  delivery : GoodDelivery
  fir : TunedFIR
  carrierOK : ∀ d : View K (X 4), d.CarrierOK Ep.carrier eps0
  pde : PDEKit

-- end internal

def BeamConditions [Epoch] : Prop := /-impl-/ BeamRequirements

/-- Collect hypotheses on design, geometry, etc., for Beam results. -/
class BeamOK [Epoch] : Prop extends Ladder, Designed, SceneOK where
  conditions : BeamConditions

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
