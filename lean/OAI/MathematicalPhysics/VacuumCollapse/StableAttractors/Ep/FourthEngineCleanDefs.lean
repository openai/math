module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthViewWork
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPrices

/-!
# Clean variations

Normalized cleanliness estimate used for the sensor and emission tests
(EIClose, EEngine, Close). It is a condition on **directions**, not on the
actual field moved a small amount in the direction.

Here we record the low-order gain needed in linearized residuals. By interpolation
it also supplies a large number of derivatives, and by Taylor expansion
the corresponding gains hold for sufficiently small actual displacements.

No oscillation condition at detector locations is included; there is a
separate estimate for that. Also, the special clean responses to slot
inputs have additional structure not encoded in this predicate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER

variable [Epoch]

/-- Normalized cleanliness on the working cylinder, at testing cap. -/
structure Clean (h : ℋ TenF) : Prop where
  band : (workV 20).Band root 0.05 0 h
  acc : (workV 20).Bd (-0.20 * b) (varF h (scaleCoeff h))
  gauge : (workV 20).Bd (-0.20 * b)
    (frozenStar.varC gStar (varFreeze h (scaleCoeff h)) h)
  ein : (workV 20).Bd (-0.20 * b)
    (frozenStar.varEin gStar (varFreeze h (scaleCoeff h)) h)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
