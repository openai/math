module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksChart

/-!
# Chamber points in outward convention

Both orientations have a shrinking-chamber chart. Here we use them with the
time coordinate reversed, so increasing by one unit corresponds to dilation
by `exp 1` in spacetime. The spatial variable is unchanged.

The matching in the periodic-solution construction can use overlapping
zones instead of launch data per se. A zone includes the boundary ball.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section

noncomputable section

open Cyl

/-- Reverse chart time. -/
def taus (y : V 4) : V 4 := tx (-y 0) (sp y)

/-- Point on dilation space, given outward chamber coordinates. -/
def putAt (b : Bool) (y : V 4) : V 4 := into b (taus y)

def getAt (b : Bool) (x : V 4) : V 4 := taus (outof b x)

/-- Jacobian with chart-scale normalization. -/
def putJac (b : Bool) (y : V 4) : Mat 4 4 :=
  Real.exp (-y 0) • jacmat (putAt b) y

/-- Chamber metric, normalized by chart scale. -/
def gout (b : Bool) (g : Fabric) (y : V 4) : Mat 4 4 :=
  pull (met g (putAt b y)) (putJac b y)

def zone (b : Bool) (r : ℝ) : Set (V 4) :=
  putAt b '' {y | rad (sp y) ≤ r}

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
