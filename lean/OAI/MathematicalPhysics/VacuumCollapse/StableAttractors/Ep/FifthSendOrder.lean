module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendFinal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayout
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInk
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInkMin

/-!
# Ordering printing momenta in the nominal placement

Downstream of layout; no pose/seat dependency. We request
Eulerian spatial momenta in a small bundle near the axis set by `inkDir`.
We ask both for pairwise separation with some spare margin (for
transversality), and frequency gap tests to exclude parasitic beams.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

variable [Epoch]

structure InkSpecs (ink : ℋ (Port → X 3)) : Prop where
  range : Ev (∀ p, board.Printing p →
    InkOK (ink p) ∧ len (ink p) ∈ Set.Icc inkMin (2 * inkMin))
  sep (i : ℋ Bool) (p q : ℋ Port) (hp : Ev (board.Prints p i ∧ board.Prints q i ∧ p ≠ q)) :
    K.Lo 0 ((len (ink p))⁻¹ • ink p - (len (ink q))⁻¹ • ink q)
  angle (i : ℋ Bool) (p q : ℋ Port) (hp : Ev (board.Prints p i ∧ board.Prints q i ∧ p ≠ q)) :
    tiltScale.Lo 0 ((stationI (printAxis i)).inv.bil
      (Ray.cov (stationI (printAxis i)) 0 (ink p))
      (Ray.cov (stationI (printAxis i)) 0 (ink q)))
  gap (i : ℋ Bool) : Far.PrintGap K (board.slots (.print i))
    (stationI (printAxis i)).inv
    (fun a => Ray.cov (stationI (printAxis i)) 0 (ink (board.ofSlot (.print i) a)))

/-- Requested printing momenta. -/
def inkOrder : ℋ (Port → X 3) := Classical.epsilon (α := ℋ (Port → X 3)) InkSpecs

class InkOrders : Prop where
  specs : InkSpecs inkOrder

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
