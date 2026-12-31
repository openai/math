module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsChargeSymphony
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsJacMode

/-!
# Free-mode normalization of the linear symplectic form

Expressed just in terms of the two rescaled Weyl fields on a slice,
for compatible representatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open Action Ultra Wave.WStable
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean
open scoped InnerProductSpace

class Duet [Request] [Design] [Scene] : Prop where
  symplectic : Ev (∀ x y : Tune, Tune.real x → Tune.real y → ∀ t v w,
    Plain {t} v → Plain {t} w →
    (∀ p ∈ iSlab {t}, (v p).F = eyeMix x p) →
    (∀ p ∈ iSlab {t}, (w p).F = eyeMix y p) →
    sympl t v w = (⟪x, Tune.J y⟫_ℂ).re)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
