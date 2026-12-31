module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOK
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowBook
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthRaysGoodDelivery
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsTunedDefs
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOK

-- internal

/-!
# Accessing the `BeamOK` implementation facts
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BeamOK

set_option autoImplicit false
noncomputable section
public section

variable [Epoch] [BeamOK]

theorem rim : Rims := /-impl-/ conditions.rim

theorem book : LowBook := /-impl-/ conditions.book

theorem delivery : GoodDelivery := /-impl-/ conditions.delivery

theorem fir : TunedFIR := /-impl-/ conditions.fir

theorem carrier : ∀ d : View K (X 4), d.CarrierOK Ep.carrier eps0 := /-impl-/
  conditions.carrierOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BeamOK
