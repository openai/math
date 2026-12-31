module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerRun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphHorizon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Guide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.PinData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.PinInput
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CreasePaint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldReady

/-!
# Crease construction: input criteria

These are cut points for the C-specific parts of the construction:

* `Orbital`: pin conditions at the limiting tangent station, for
  Ii3 and Ik1 below.
* `CoreTests`: actual expanding chamber. An infinite chain of
  timelike signals as in Ii; metric input for pin dynamics.
* `OuterWalls`, `SkyTop`: layout details for the exterior, in
  addition to shared `Workspace`/ready hypotheses.
* `OuterTests`: communication across the exterior, including the
  criterion for visibility (Ij2.1). Involves only one seam.

Not included here: shared tests like the timelike window signals
(see the World files).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set Topology World

/-! ## At calibration (limiting station only) -/

@[instance_reducible] def corePin [ECore] : PinData where
  pin := ECore.src 0

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Merger] attribute [instance] SmoothBranching.Crease.corePin

class Orbital [BaseStation] [ECore] : Prop where
  station [Stride] : ∃ z : Slope.Z, z.1 = ECore.src 0 ∧
    PinStation annulus Stride.T BaseStation.ge z
  mem (t : ℝ) : ECore.src t ∈ interior annulus
  causal (a b : ℝ) (hab : a ≤ b) :
    (Lor.ofSlice BaseStation.ge).Causal (Graph.chamber univ)
      (tx a (ECore.src a)) (tx b (ECore.src b))
  cont : Continuous ECore.src
  periodic : Function.Periodic ECore.src BaseStation.P

/-! ## On actual chambers (sequence statements) -/

/-- Fixed-launch pin input. -/
def PinSetup (m : V 4 → Mat 4 4) (T : ℝ) (x : V 3) : Prop :=
  (∀ p ∈ eCoords, Sliced (m p)) ∧
  ∃ (g₀ : V 4 → Mat 4 4) (z : Slope.Z) (L : ℕ → ℝ),
    z.1 = x ∧ PinStation annulus T g₀ z ∧ PinActual annulus T g₀ m L

class CoreTests [Chambers] [PinData] : Prop where
  pin : ∀ᶠ n in atTop, PinSetup (Chambers.ge n) Chambers.period PinData.pin
  chain : Guide.HasChain annulus Chambers.period PinData.pin Chambers.ge

/-! ## On assembled workspaces -/

section
variable (w : Workspace)

/-- Reachable from a specified E seam. -/
def reach (t : ℝ) : Set w.N :=
  {x | ∃ q ∈ w.E, w.t q = t ∧ w.h.Causal w.W q x}

/-- Single-seam communication criteria across the exterior.
The seam lies at a strictly negative time in chamber E.

* The artificial sides of the upper region are in the chronological
  future of seam points near the pin.
* On each Scri generator there's an early point, unreachable even
  causally from this seam.
* From each data surface point one can signal either to an early
  point of Scri or else to **all** reachable points there.
-/
structure Exterior (F : Sky w.N) (t : ℝ) (U : Set (V 3)) : Prop where
  side : ∀ x ∈ w.Upper \ w.D, ∀ z ∈ U, w.h.Chron w.W (w.ec.symm (tx t z)) x
  early : ∀ θ, ∃ u < F.top, F.e (u, θ) ∉ reach w t
  vision : ∀ x ∈ range w.σ,
    (∃ y ∈ w.D \ w.P, y ∉ reach w t ∧ w.h.Chron w.W x y) ∨
    ∀ y ∈ w.D \ w.P, y ∈ reach w t → w.h.Chron w.W x y

/-- Each generator comes up to a temporary boundary point. -/
def SkyEnds (F : Sky w.N) : Prop :=
  ∀ θ, ∃ x ∈ w.Upper \ w.D, x ∈ closure ((fun u => F.e (u, θ)) '' Iio F.top)

end

class OuterWalls [Chambers] [Worlds] : Prop where
  walls : ∀ᶠ n in atTop, let w := Worlds.w n
    Geometry w ∧ BoxMatch w.g w.ec w.ann (Chambers.ge n)

class SkyTop [Worlds] [Skies] : Prop where
  ends : ∀ᶠ n in atTop, SkyEnds (Worlds.w n) (Skies.sky n)

class OuterTests [Chambers] [Worlds] [Skies] [PinData] : Prop where
  tests : ∃ U ∈ 𝓝 PinData.pin, ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop,
    Exterior (Worlds.w n) (Skies.sky n) (pinTime Chambers.period k) U

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease
