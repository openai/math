module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasPayload

/-!
# Radial nomenclature

Angles and directions in the punctured disk.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

section
variable [Zoom]

def depth (x : K) : K := wallAngle - x

def rhoAt (p : KV 4) : K := 2 * krad (space p)
def angleAt (p : KV 4) : K := angle (rhoAt p)
def dirAt (p : KV 4) : KS2 := KSph.toSph (space p)

end

variable [Request] [Design] [Block]

/-- Angles corresponding to the full `sea`. -/
def voyage (w r : ℝ) : Set K :=
  {x | (bodyAngle 3 ≤ x ∨ x ∈ relBall w (bodyAngle 3)) ∧
    (x ≤ wallAngle ∨ x ∈ kBall r wallAngle)}

/-- Finest temporal frequency exponent of a launched pulse. -/
def pitchExp : ℝ := (s 800 : ℝ) - s 470

open Wave Wave.Lab

structure Through [Loom] (w : ℝ) (g : LabTen) : Prop where
  price (θ x) (hx : x ∈ sea w (c 170)) : Price 0 (g θ x)
  regular : RegularZ (w + (s 800 : ℝ)) (Function.uncurry g) (Set.univ ×ˢ sea w (c 170))
  wall (θ x) (hx : x ∈ sea w (c 170)) (hr : 1 / 2 ≤ krad (space x)) :
    Hol (Function.uncurry g) (kBall (c 170) (θ,x))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
