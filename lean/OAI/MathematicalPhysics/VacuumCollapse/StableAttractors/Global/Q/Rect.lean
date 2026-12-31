module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Shell

/-!
# Rectangles in retarded and reciprocal optical coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Endpoints of coordinate intervals, ordered from initial to final faces. -/
structure Rect where
  u₀ : ℝ
  u₁ : ℝ
  y₀ : ℝ
  y₁ : ℝ

namespace Rect

/-- Forward or backward evolution, nontrivial durations. -/
def Ok (R : Rect) : Prop :=
  (R.u₀ < R.u₁ ∧ R.y₁ < R.y₀) ∨ (R.u₁ < R.u₀ ∧ R.y₀ < R.y₁)

def region (R : Rect) : Set Plane :=
  Set.uIcc R.u₀ R.u₁ ×ˢ Set.uIcc R.y₀ R.y₁

/-- Outgoing initial face. -/
def onOut (R : Rect) : Set Plane := {z ∈ R.region | z.1 = R.u₀}

/-- Incoming initial face. -/
def onIn (R : Rect) : Set Plane := {z ∈ R.region | z.2 = R.y₀}

def corner (R : Rect) : Plane := (R.u₀, R.y₀)

end Rect

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q
