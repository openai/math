module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasBasin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Door
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Force

/-!
# Delivery to a cone

The restriction and comparison step between matching the screen
and launching the pencils or pulses. `PayloadTheory` needs only
forward restriction to the reference cones, with the width and
comparison properties stated in `Payload`. The axes in the
conclusion may be fixed at a sufficiently close pivot.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Echo
open scoped Matrix

namespace Pulse
variable [Request] [Design] [Block] [Loom] [Tidy] [Portal]

class PayloadTheory : Prop where
  thru {R : Range} {j g} :
    R.Full j 0 g → R.Valid j → R.k ≤ c 130 → Through R.w g
  linseed {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
      [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B] {S : Stage} {k j v} {m : TField A} :
    (Range.mk k S.P S.Q S.w 1).Full j v m →
    (Range.mk k S.P S.Q S.w 1).Valid j → k ≤ c 130 → S.OK → Linseed S m
  through {q k P σ p M χ} :
    Enabled q k P σ p M χ → k ≤ c 130 →
    Through q.width (grow q P.s σ p M χ)
  payload {q k P σ p M χ Q G} :
    Enabled q k P σ p M χ → k ≤ c 130 → P.g.u 0 ≠ 0 → P.g.q 0 = 0 →
    Era P σ.ν (regular P.s σ p) G → Qᵀ * Q = 1 →
    Price (s 510) (Q - getQ (centerConn (regular P.s σ p))) →
    Payload ⟨P, Q, q.width, σ.ν, G⟩ (regular P.s σ p) (grow q P.s σ p M χ) q

end Pulse

namespace Range.FieldOK
export Pulse.PayloadTheory (thru linseed)
end Range.FieldOK

namespace Enabled
export Pulse.PayloadTheory (through payload)
end Enabled

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
