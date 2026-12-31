module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayout
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.FourthRaysDelivery
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLaw

/-!
# Propagator specification on installed ducts

Verified in `Installation`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public class GoodDelivery [Epoch] : Prop where
  good {p : ℋ Port} (i : ℋ ℤ) : Ev (board.HasOut p) →
    Duct.Delivery (duct p i) frozenStar g0
  thin {p : ℋ Port} (i : ℋ ℤ) : Ev (board.HasOut p) → ¬ K.Lo 0 (duct p i).radius

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
