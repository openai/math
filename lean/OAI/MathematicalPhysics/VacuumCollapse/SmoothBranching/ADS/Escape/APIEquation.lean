module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.APIBeacon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.APIBounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.APITail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISpine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPIFields

/-!
# The differentiated equation for the escape argument

* `w = ∂^D v` solves, on an interval, a first-order-in-time
  operator equation modulo controlled errors.
* This equation matches the weight problem: scalar positivity
  implies matrix positivity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Ultra Micro RM Years Action
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Request] [Design] [Dial] [Fleet] [Cargo]

def topDeriv [Moment] [Voyage] [Aim] [UIdx] : RawField :=
  framesOp (List.replicate D 0) rawV

variable [Scene]

/-- Controlled with one derivative in the warm interval. -/
def Slop [Span] (x : Hy RawField) : Prop :=
  ∃ e : Hy RawField, OBall coarse (temp 1) e 1 ∧ Ev (gate warm x = gate warm e)

variable [Stage] [Vessel]

/-- A completion for the symbol calculation. The smallness condition
is meant literally on each side; either at the wall. -/
structure Fitted [Span] [Voyage] [Shot] (f : Hy (ESU → Phase)) : Prop where
  low (b : Bool) : LowCoeff (mast f b)
  contact : Ev (Set.EqOn f actual (iSlab warm))
  small (ε : ℝ) (h : 0 < ε) : Ev (∀ (p : ESU) (b : Bool), (if b then 0 ≤ ESU.z p else ESU.z p ≤ 0) →
    ‖mast f b p - 1‖ ≤ ε)

variable [Pace] [Bench]

/-- Output of the escape function construction. -/
class WeightAPI : Prop where
  build [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Sharp] [Sealed] [AtZero]
    {f : Hy (ESU → Phase)} (hf : Fitted f) :
    Ev (Smaller phV) ∧ ∃ P : Hy Pen, Beacon f P

class EquationAPI : Prop where
  build [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Sharp] [Sealed] [AtZero] :
    ∃ f : Hy (ESU → Phase), Fitted f ∧
    ∃ B : Hy (Nib Ix.State Ix.Phase), Nib.OK B ∧
      (∀ P : Hy Pen, Beacon f P → Polarity B P) ∧
      Slop (B.right topDeriv) ∧ Slop (B.left topDeriv)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape
