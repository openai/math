module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondEModel

/-!
# Global temporal extension of metric

A canonical extension continuous in the input on both tubes.
For ray ODE purposes etc.; no wave equation required of the extension.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel

set_option autoImplicit false
@[expose] public section
noncomputable section

open Cyl Set

/-- Extend past the rim by pulling back from the other cylinder. -/
def past (m : CoreModel) (s : Side) : GField :=
  fun x => if rad x < 1 then m.G s x else pullMetric (cross s) (m.G s.other) x

/-- A continuous width through which the pullback still has temporal clock. -/
def width (m : CoreModel) (s : Side) : ℝ :=
  min 0.02 (sInf ((fun x => max (rad x - 1) (-(m.past s x).inv.bil dtCov dtCov))
    '' {x : X 4 | rad x ∈ Icc 1 1.05})) / 2

/-- Send to the axis at large radius to stay in a temporally safe zone. -/
def fold (d : ℝ) (x : X 4) : X 4 :=
  X.cons (x 0) (Real.smoothTransition (2 - 2 * (rad x - 1) / d) • X.tail x)

/-- Metric components extended globally by radial clamping
(not a tensorial change of variables). -/
def wide (m : CoreModel) : Pair :=
  fun s => m.past s ∘ fold (m.width s)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel
