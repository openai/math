module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Bus

/-!
# Layout in the cluster

ADS `tglide`. The centers and the regions used for gliders.
Use coordinates of `T.Atlas` in units of D.

There are five glider annuli:
* main: around center 1, to launch waves on the *outside*;
* private: around each of 0–3, to launch on the *inside*.

For the Newton orbit problem in each annulus we use coordinates
centered at the corresponding `offset`, in units of `L`. See
`Glide.Test` for the Newton requirements (the main one includes
acceleration tuning).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Stage.Lane

def center : Lane → T.Center
  | .main => 1
  | .disk i => i

end Stage.Lane

namespace T.Glide

open Stage

/-- Scale constants. Like `Ridge`, these don't use a choice of slots. -/
class Loop where
  /-- Length unit for each annulus. -/
  L : Lane → ℝ
  /-- Boost normalization: divide the Newton potential by G². -/
  G : Lane → ℝ
  /-- Borders in X on the main annulus. -/
  xmin : ℝ
  xmax : ℝ
  /-- Derivative order, for detecting the Wronskian. -/
  order : ℕ

namespace Loop

variable [Ridge]

def r (lane : Lane) : ℝ := Ridge.offset lane.center

variable [Loop]

def left (i : Center) : ℝ := Ridge.offset i - 10 * L (.disk i)
def right (i : Center) : ℝ := Ridge.offset i + 10 * L (.disk i)

/-- The private boxes, even with half-size 10, are disjoint; that for
1 lies in the central hole for the main annulus; the others are outside. -/
class Layout : Prop where
  L_pos (lane) : 0 < L lane
  G_pos (lane) : 0 < G lane
  xmin_bounds : -1.1 < xmin ∧ xmin < -0.9
  xmax_bounds : 0.9 < xmax ∧ xmax < 1.1
  satellite_L : right 3 < r .main + L .main * xmin
  core : 10 * L (.disk 1) < L .main * (1/4)
  satellite_R : r .main + L .main * xmax < left 2
  large : right 2 < left 0

def box (lane : Lane) : Set (Fin 2 → ℝ) :=
  {z | 1/4 < ‖z‖ ∧ ‖z‖ < 2 ∧ (lane = .main → xmin < z 0 ∧ z 0 < xmax)}

def loc (lane : Lane) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![r lane + L lane * z 0, L lane * z 1]

def ambient (θ x : Fin 2 → ℝ) : ℝ :=
  -(tilt 0) * x 0 +
  ∑ i : Center,
    Ridge.power θ i 0 * Real.log (Real.sqrt ((x 0 - Ridge.offset i)^2 + (x 1)^2))

/-- The prograde potential in annulus units. Private gliders need the
Newton model only with θ set to zero. -/
def potential (lane : Lane) (θ z : Fin 2 → ℝ) : ℝ :=
  ambient (if lane = .main then θ else 0) (loc lane z) / G lane ^ 2

end Loop
end T.Glide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
