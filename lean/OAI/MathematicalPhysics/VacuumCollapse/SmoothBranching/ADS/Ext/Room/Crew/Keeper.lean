module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomCrewSeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Session

/-!
# Supplying the station program

The station solve needs motion estimates through certain chambers. For
the expensive sharp estimates we want only the relevant layers present.
Blend two operators: an appropriate subset for use through the chamber,
the principal one elsewhere. Estimates including divergence recovery
are for the resulting actual wave load during correction, thanks to
the comparisons up to a high price.

See ADS `rell`, `rattach` (opening probes).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Crew

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc EE.Spot Ell
open Radial Station

section
variable [Request] [Design] [Forecast] [Zoom]

/-- Turns used for stationary solves: axial rotations, reversal and
translations (including dropping the spectator). -/
def still : Set Turn :=
  {h | h.O = 1 ∨ h.O = AxK.revM ∨ ∃ z, h.O = AxK.rotM z}

/-- Extension of stationary data, inert in spectator. -/
def static (g : MetricSlice K) : Sheet := fun x => g x.2

/-- Coarse shutter on the spatial radius, supported through 0.30 and
one through 0.299. -/
def shutter (x : Point) : K :=
  K.smoothTransition ((AxK.srad x - 2.7) * 1000) *
  K.smoothTransition ((3.3 - AxK.srad x) * 1000)

/-- Inputs for the stationary wave load. -/
structure Keeper where
  base : Agency
  sharp : Agency
  mask : Point → K

namespace Keeper

variable (k : Keeper)

/-- The load for the program. -/
def load (g : MetricSlice K) : MetricSlice K :=
  fun x =>
    shutter x •
      ((1 - k.mask x) • k.base.load (static g) (0, x) +
       k.mask x • k.sharp.load (static g) (0, x))

structure Range (d : Dial) : Prop where
  width : ∀ i ≤ d.N + 1, d.width i ∈ Set.Icc 0 d.y.crewWidth
  start : d.y.f * d.y.menu.v 234.2 ≤ d.start
  goal : d.goal ≤ d.y.f * d.y.menu.v 240.5

/-- Probes for which this coefficient plays a role. -/
def needed (c : Point → K) (P : Roger) : Roger :=
  {a ∈ P | ∃ t ∈ delta, c (a t).2 ≠ 0}

structure Tests (d : Dial) (A : Arena) (i : ℕ) : Prop where
  test : Test (A.probe i)
  shrinks : A.probe (i + 1) ⊆ A.probe i
  through : ∀ a ∈ A.probe (i + 1), Arc (fun t => shutter (a t).2)
  mask : Mask (d.width (i + 1)) (A.probe (i + 1)) k.mask
  base : k.base.Feels (d.width i) (A.probe i) (d.width (i + 1))
    (needed (1 - k.mask) (A.probe (i + 1)))
  sharp : k.sharp.Feels (d.width i) (A.probe i) (d.width (i + 1))
    (needed k.mask (A.probe (i + 1)))

structure Hired (d : Dial) (A : Arena) (seed : MetricSlice K) (lam : K) : Prop where
  range : Range d
  base : k.base.Strong
  sharp : k.sharp.OK
  base_spin : k.base.Spin still
  sharp_spin : k.sharp.Spin still
  base_year : k.base.y = d.y
  sharp_year : k.sharp.y = d.y
  base_pivot : k.base.pivot = static seed
  sharp_pivot : k.sharp.pivot = static seed
  /-- At the initial station only: the cosmological constant used in
  the elliptic solution can differ from the physical one. -/
  lambda : Price (d.goal + 10 * d.gain) (lam - k.base.lam)
  tests : ∀ i ≤ d.N, k.Tests d A i
  recovers : ∀ i ≤ d.N,
    ∀ x ∈ A.deep i ∩ shell 0.30, k.base.FreeAt 0 x (d.ask i + 20 * d.gain)
  erases : k.base.Cheap {x | x.2 ∉ shell 0.299} d.y.crewCut
  compare : ∀ g, k.base.Standing g → k.sharp.Standing g →
    ∀ x, k.mask x ≠ 0 →
      Price d.y.crewCut (k.base.load g (0, x) - k.sharp.load g (0, x))

/-- Agreement to the *principal* wave operator. -/
structure Earned (d : Dial) (g : MetricSlice K) (lam : K) : Prop where
  standing : k.base.Standing (static g)
  agrees (v) : Price d.y.crewCut (slice (k.base.load (static g)) v - k.load g)
  effective (v) : Price (d.goal + 10 * d.gain)
    (slice (k.base.eff (static g)) v - (Station.ein lam g + k.load g))

structure Service (d : Dial) (A : Arena) (seed : MetricSlice K) (lam : K) : Prop where
  rules : Rules d A seed lam k.load
  earns {i} {g} (hi : i ≤ d.N) : Eligible d A seed i g → k.Earned d g lam

end Keeper

end

class KeeperTheory : Prop where
  service [Request] [Design] [Forecast] [Zoom]
    {k : Keeper} {d : Dial} {A : Arena} {seed : MetricSlice K} {lam : K}
    (hk : k.Hired d A seed lam) :
    k.Service d A seed lam

  fit_static [Zoom] {g : MetricSlice K} {w : ℝ} {P : Roger} (hg : Warm w P g) :
    Fit w (static g)
  invariant_static [Zoom] {g : MetricSlice K} (hg : KSymM g) :
    invariant still (static g)
  stationary_slice [Zoom] {g : Sheet} (hg : invariant still g) (hs : symmetric g)
    (v : K) :
    KSymM (slice g v)
  slice_eq_of_still [Zoom] {g : Sheet} (hg : invariant still g) (v v' : K) :
    slice g v = slice g v'

  shutter_arc [Zoom] {a : K → Point} (ha : Arc a)
    (h : ∀ t ∈ delta, High 0 (AxK.srad (a t) - AxK.srad (a 0))) :
    Arc (fun t => shutter (a t))

export KeeperTheory (service fit_static invariant_static stationary_slice
  slice_eq_of_still shutter_arc)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Crew
