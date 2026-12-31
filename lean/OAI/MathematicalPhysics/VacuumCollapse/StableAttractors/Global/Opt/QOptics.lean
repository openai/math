module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.QCoords
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphere

/-!
# Optical coordinates

For the double null analysis of [V], Q and R. Our rectangular coordinates:

* `x = (-Y, r θ)` where `θ ∈ S²`, `r = -u > 0` and `Y = (-u)y`.
  See `Q.projectBasic`. Here `r` does *not* stand for an areal radius.
* Optical functions `u` (`ret`) and `y` (`uncY`); Scri will be at `y = 0`.
* `L`, `N` as in [V], Q0.1 and Q2, before the Q7 rescalings. In particular,
  `L` and `U` are defined by the chart alone: the `-y` direction and the
  `u` direction in `(u, y, θ)` coordinates. The metric condition `Form`
  makes `L` the outgoing and `N` the incoming null normal to the angular
  sections; it leaves freedom for a shift (`N` need not be parallel to `U`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt

set_option autoImplicit false

/-- Angle θ. -/
def dir (x : X 4) : X 3 := ang (X.tail x)

def du (x : X 4) : X 4 := fun i => pd i ret x

def dy (x : X 4) : X 4 := fun i => pd i uncY x

/-- Orientation, including at Scri. (-dY is temporal only in the interior.) -/
def τ (x : X 4) : X 4 := du x - dy x

/-- Outgoing null generator L = -∂y. -/
def L (x : X 4) : X 4 := X.cons (-ret x) 0

/-- ∂u. -/
def U (x : X 4) : X 4 := X.cons (uncY x) (-dir x)

/-- Lift of a tangent to the angle sphere. -/
def A (x : X 4) (v : X 3) : X 4 := X.cons 0 ((-ret x) • v)

/-- N = grad y, incoming null direction. -/
def N (x : X 4) (g : Mat 4) : X 4 := g.inv.mv (dy x)

/-- Cross coefficient (positive). -/
def f (x : X 4) (g : Mat 4) : ℝ := -g.bil (L x) (U x)

/-- Section metric, tested on arbitrary tangent vectors. -/
def sect (x : X 4) (g : Mat 4) (v w : X 3) : ℝ := g.bil (A x v) (A x w)

/-- Double null metric form in the chosen coordinates. The last condition
says L is outward orthogonal to outgoing leaves {u = c}, in particular
null; the sign of f fixes the co-orientation of the two optical functions. -/
structure Form (x : X 4) (g : Mat 4) : Prop where
  ret_neg : ret x < 0
  lorentz : IsLorentz g
  f_pos : 0 < f x g
  null : dy x ⬝ᵥ N x g = 0
  L_flat : g.mv (L x) = (-f x g) • du x

/-- Physical metric, up to a possible constant factor (used at `y > 0`). -/
def phys (h : X 4 → Mat 4) (x : X 4) : Mat 4 := ((uncY x)⁻¹)^2 • h x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt
