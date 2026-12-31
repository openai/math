module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeSwitch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDefs

/-!
# Conventions for central cones

A vertex is an interior event `x`; we call its time `u`. Each sky
direction gives a ray, which we parametrize by `t` (slice time in the
relevant chart). Its *legs* are:
* `past`: the interior ray up to (and including) the vertex;
* `future`: the interior ray from the vertex through its exit;
* `outer`: the ray from birth onward in the exterior.

Directions always mean future propagation. In raw rank tests we simply
use a nonzero spatial momentum. In optical coordinates we use the sky
normalization in `Sky.phase` (see `SkyCoord`).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Set Ray

/-- Which leg of the central cone ray. -/
inductive Leg
  | past
  | future
  | outer
  deriving DecidableEq

def Leg.side : Leg → Side
  | .past | .future => .inner
  | .outer => .outer

/-- Spatial momentum sky derivative has rank on the angular directions. -/
def SkyRank (f : X 3 → X 3) (p : X 3) : Prop :=
  ∀ w, p ⬝ᵥ w = 0 → fderiv ℝ f p w = 0 → w = 0

/-- A timelike line in the closed tube, used to define cone coordinates. -/
structure IsLine (k : ℕ∞) (g : Pair) (R : ℝ) (a : ℝ → X 3) : Prop where
  reg : ∀ t, CAt k a t
  bound : ∀ t, len (a t) ≤ R
  time : ∀ t, Timelike (g .inner (X.cons t (a t))) dtCov (X.cons 1 (deriv a t))

/-- Domain covered by the central cone foliation for a leg. -/
def Leg.region (l : Leg) (h : Side → Horizon) : Set (X 4) :=
  match l with
  | .past => {x | gap (h .inner) x < 0}
  | .future => tube 1
  | .outer => {x | x ∈ tube 1 ∧ 0 < gap (h .outer) x}

/-- Point is off the vertex line, for a given leg. -/
def Leg.Off (l : Leg) (a : ℝ → X 3) (x : X 4) : Prop :=
  l = .outer ∨ X.tail x ≠ a (x 0)

/-- Endpoint time is not vertex time (automatic for outer). -/
def Leg.Away (l : Leg) (u t : ℝ) : Prop :=
  l = .outer ∨ t ≠ u

/-- Allowed endpoint times of a leg, for exiting ray from (`u`,`z`). -/
def Leg.times (l : Leg) (g : Pair) (u : ℝ) (z : Phase 3) : Set ℝ :=
  match l with
  | .past => Iic u
  | .future => Icc u (endTime g u z)
  | .outer => Ici (birth g u z)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
