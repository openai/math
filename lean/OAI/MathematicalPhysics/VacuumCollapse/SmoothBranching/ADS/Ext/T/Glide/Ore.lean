module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Wake
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.WeylAxis

/-!
# Inputs for the selection of a glider annulus

ADS `tglide`. A merit of the toroidal construction is that we have
stationary in-vacuum regions with very well controlled optics. Here
we specify the input control for finding and tuning the gliders.

All annulus constructions in this file are at the block zoom. We
use the **computational** Cartesian metric, so e.g. on a private
disk we don't have to carry a screw as a separate parameter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Stage Ultra ZoomCalc
open scoped Matrix

/-- Coefficients for the pp chart; see `Spine`. -/
structure Boost (R : Type) where
  ut : R
  uz : R
  vz : R

def Spine.boost {R : Type} (b : Spine R) : Boost R := ⟨b.ut, b.uz, b.vz⟩

namespace Boost

variable [Request] [Design] [Block] [Ridge] [Loop] [Zoom] (b : Boost K) (a : Belt)

/-- To normalized unboosted coordinates of `Belt`. -/
def fiber : KMat 2 2 :=
  Matrix.of <| vec2
    (vec2 (b.ut / a.len / K.real (√3)) 0)
    (vec2 (3 * b.uz / a.len) (3 * b.vz / a.len))
def basis : KMat 4 4 := diag2 (b.fiber a) 1

/-- Metric in the pp frame, at zero fiber coordinates. -/
def pp (g : MetricK) (z : KV 2) : KMat 4 4 :=
  (b.basis a)ᵀ * a.met g z * b.basis a

structure Sized : Prop where
  ut_pos : 0 < b.ut
  uz_pos : 0 < b.uz
  vz_pos : 0 < b.vz
  ut : BothLimited b.ut (a.len / a.mag.h)
  uz : BothLimited b.uz (a.len / a.mag.h)
  vz : BothLimited b.vz (a.len * a.mag.h)

end Boost

/-- Metric profile for the Newton model. -/
def ppModel [Ridge] [Loop] [Zoom] (lane : Lane) (θ z : KV 2) : KMat 4 4 :=
  let v := shadowZ (KV 2 × KV 2) K (Function.uncurry (Loop.potential lane)) (θ, z)
  diag2 (Matrix.of (vec2 (vec2 (-2*v) 1) (vec2 1 0))) 1

variable [Request] [Design] [Block] [Ridge] [Loop]

local notation "belt" => Belt.base

/-- Profile approximations, pointwise tests throughout the box. -/
structure Ore (lane : Lane) (g : MetricK) (b : Boost K) (θ : KV 2) (r : ℝ) : Prop where
  sized : b.Sized (belt lane)
  pp {z} : z ∈ (belt lane).box →
    Price r (b.pp (belt lane) g z - ppModel lane θ z)
  zero {z} : z ∈ (belt lane).box →
    Price r ((belt lane).met g z - keta 4)
  affine : ∃ c : KMat 4 4, ∀ z ∈ (belt lane).box,
    Price (DVal + r)
      ((belt lane).met g z - c -
        ((belt lane).len * K.real (2/(3*√3)) * z 0) • keta 4)

/-- Regular outside rings in the unboosted coordinates:
the region of interest is over `box`. -/
def Weld (lane : Lane) (g : MetricK) (w : ℝ) : Prop :=
  Adapted w (belt lane).box ((belt lane).met g)

structure Ship (lane : Lane) (g : MetricK) : Prop where
  symmetries : Symmetries g (belt lane).area
  vacuum {X} : X ∈ (belt lane).area → EE.Spot.ricci g X = 0
  cart : Adapted (s 403) (belt lane).area g

def NoTwist (lane : Lane) (g : MetricK) : Prop :=
  ∀ X ∈ (belt lane).area, Ell.Orbit.Z g X = 0

def HessCart (lane : Lane) (g : MetricK) : Prop :=
  ∀ X ∈ (belt lane).area, ∀ j : ℕ, j ≤ 2 →
    ∀ v : Fin j → KV 4, Limited v →
      Limited (((DZ / hZ)^j) • iterZ j g X v)

/-! ## Contracts -/

def knobs : Set (KV 2) := disc (s 275) 0

/-- Family for tuning the main glider. -/
class Gold where
  g : KV 2 → MetricK
  boost : KV 2 → Boost K
  ship {θ} : θ ∈ knobs → Ship .main (g θ)
  ore {θ} : θ ∈ knobs → Ore .main (g θ) (boost θ) θ (s 290)
  twist {θ} : θ ∈ knobs → NoTwist .main (g θ)
  hess {θ} : θ ∈ knobs → HessCart .main (g θ)
  joint : Adapted (s 279) (knobs ×ˢ (belt .main).box)
    (fun x => (belt .main).met (g x.1) x.2)
  boost_reg : Adapted (s 279) knobs (fun θ => (boost θ).fiber (belt .main))

/-- Inputs for naked private gliders. -/
class DiskBase where
  g : Center → MetricK
  boost : Center → Boost K
  ship (i) : Ship (.disk i) (g i)
  weld (i) : Weld (.disk i) (g i) (s 279)
  ore (i) : Ore (.disk i) (g i) (boost i) 0 (s 286)
  twist (i) : NoTwist (.disk i) (g i)
  hess (i) : HessCart (.disk i) (g i)

/-- Pre-adjustments on main are allowed from this class. -/
structure Adjusted [Gold] (θ : KV 2) (g : MetricK) : Prop where
  ship : Ship .main g
  weld : Weld .main g (s 280)
  delta {X} : X ∈ (belt .main).area → Price (s 550) (g X - Gold.g θ X)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide
