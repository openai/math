module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Ring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SoloTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarTheory

/-!
# Pointwise pulse solution

ADS qpre: the exact linearized station solver for a cone force.
We give the repaired right-hand side, its bounds needed for paths,
and the drive response together with a witness for work identities.
Uniqueness properties and passage to families are handled separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab

variable [Request] [Design] [Block] [Loom] [Tidy] [Portal] [Solo] [Kiosk.Feedback]

class Telegram : Prop where
  reply {q P X σ p μ χ T f} :
    Post q P X σ p μ χ T f →
    let N := panel q (some μ)
    let b := (solo q P.s σ p (some μ) χ).sound
    let Q := (lead q P.s σ p).Q
    let ζ := cutValve q.width
    let F := toRes b.1 f
    Kiosk.Mandate N σ Q b ζ F ∧
    Kiosk.CostF (T - s 810) (Kiosk.cutDefect Q b ζ F) ∧
    ∃ D, Receipt q P X σ p μ χ T f D ∧
      ∃ h, Kiosk.Tangent N σ Q b h ∧
        Kin.SameB ftn (Kiosk.dLoad N σ Q b χ h) (-Kiosk.prepay N Q b ζ F) ∧
        dmom σ b.1 h.1 = 0 ∧ dDrive σ h.1 = D

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
