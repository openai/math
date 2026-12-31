module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveCore

/-!
# Slot apertures

The exterior compact WKB construction uses a number of aperture signals:
launch footprint, how far on the ray, strip offset, and also position
in the slot pattern. Here are conventions for these signals, and the
slot **badge** itself. See bchirp (especially slotting) and breact.

* **Face** (on a wing, in patch coordinates): guard used for where a
  mask or hard wave can be active. Constrains launch, canvas and strip.
* For a hard wave there's also a **badge** guard: at the current mask
  clock time we must be appropriately placed in a slot.
* **Shutter**, **fringe**, **taper**: cutoffs. Chosen for instance to tap an
  operator's output smoothly, while reproducing the output on the inside.
* **Glow**: narrower cutoffs for seeds.

We use fixed margins in a way that allows transporting guards, taking
derivatives, moving children in a propagation step, etc.

## Slot pattern

* The mask clock has period 1; split into lanes. Inside a lane we
  encode a slope `v` (position within the lane).
* We use microstructure to locate discrete values of slope, sample
  also on a launch mesh, and provide an extra angle. Sampling allows
  locally constant reading: slot center, a mesh point with its offset,
  and the extra angle.
* We use centered fractions for finding position. For nice behavior
  of the readings taken individually, we taper fractions near the rim,
  and also report a confidence signal.

See also `B.Stave.Core` (geometry, strip).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open DSL Stave ZoomCalc

variable [Zoom]

namespace SlotAperture

/-- `x ≤ y` up to infinitesimal; useful for closed guards. -/
def ShadeLE (x y : K) : Prop := ¬ Bright (x - y)

/-- Ramp, with interval of transition `(lo, hi)`. -/
def ramp (lo hi x : K) : K := K.smoothTransition ((x-lo)/(hi-lo))

/-- Even cutoff, with plateau through radius `lo` and support through `hi`. -/
def cap (lo hi x : K) : K :=
  ramp (-hi) (-lo) (-x) * ramp (-hi) (-lo) x

/-- Centered fraction. -/
def cfrac (x : K) : K := x - (x + 1/2).floor

/-- Taper the fraction near the rim. -/
def trim (x : K) : K :=
  cfrac x * cap 0.46 0.47 (cfrac x)

/-- A confidence signal: where nonzero, the reading is exact. -/
def trust (x : K) : K :=
  cap 0.43 0.44 (cfrac x)

end SlotAperture

open SlotAperture

namespace Wing

variable (w : Wing K)

/-- Canvas taper. -/
def fringe (a : Coord K) : K :=
  ramp 0.2 0.3 (w.canvas a)

/-- Canvas marker extending beyond the fringe. -/
def lining (a : Coord K) : K :=
  ramp 0.10 0.18 (w.canvas a)

/-- End band, including the transition of the fringe. -/
def Danger (a : Coord K) : Prop :=
  0.7 ≤ w.shine a.1 ∧ w.canvas a ∈ Set.Icc 0.10 0.40

end Wing

namespace Stave

variable (s : Stave K)

/-- Port position relative to midpoint, measured in units of port length.
Reports 0 (middle of port) if there are no tiles. -/
def offset (z : K) : K :=
  if s.tiled then cfrac (z - s.port / 2) / s.port else 0

/-- Launch and offset part of `Face`. -/
structure Open (e : Bool) (z : K) (l : Launch K) : Prop where
  shine : ShadeLE 0.75 ((s.wing e).shine l)
  offset : ShadeLE |s.offset z| 0.2

structure Face (e : Bool) (z : K) (a : Coord K) : Prop extends s.Open e z a.1 where
  canvas : ShadeLE 0.2 ((s.wing e).canvas a)

/-- Root cutoff covering `Open`. -/
def shutter (e : Bool) (z : K) (l : Launch K) : K :=
  ramp 0.6 0.7 ((s.wing e).shine l) * cap 0.25 0.30 (s.offset z)

/-- Root cutoff. -/
def taper (e : Bool) (z : K) (a : Coord K) : K :=
  s.shutter e z a.1 * (s.wing e).fringe a

/-- Launch and offset part of the seed cutoff (no canvas constraint). -/
def glow (e : Bool) (z : K) (l : Launch K) : K :=
  ramp 0.8 0.9 ((s.wing e).shine l) * cap 0.10 0.15 (s.offset z)

end Stave

namespace Pen

/-- One slot reading. -/
structure Badge where
  trust : K
  /-- Slope reading in lane. -/
  v : K
  /-- Slot positions at fine scale: component 0 for slope sampling,
  the rest for the launch mesh. -/
  r : Fin 4 → K
  /-- Sampled slope. -/
  v0 : K
  /-- Sampled launch. -/
  l0 : Launch K
  /-- Offset at sampled launch. -/
  z0 : K
  /-- Extra angle (in turns). -/
  psi : K

namespace Badge

variable {lanes : ℕ}

def center (i : Fin lanes) : K := ((i.val : K) + 1) / ((lanes : K) + 1)
def step (n : ℕ) : K := 1 / (32 * ((n : K) + 1))

/-- Read all the slot data at lane `i`. Here `t` is mask time (in turns).
Parameters: frequencies `Ω` (slope sampling),
`ω` (for mesh), `ωψ` (for extra angle),
and clip scale `δ` (for mesh inversion). -/
def read (i : Fin lanes) (Ω : K) (ω : Fin 3 → K) (ωψ δ : K)
    (w : Wing K) (z : K) (l : Launch K) (t : K) : Badge :=
  let v := trim (t - center i) / step lanes
  let rv := trim (Ω * v)
  let v0 := v - rv / Ω
  let y := fun j => w.knit l j + ω j * v0
  let ry := fun j => trim (y j)
  let l0 := l - (clipMat δ (w.mesh l)).mulVec ry
  {
    v := v
    r := Fin.cons rv ry
    v0 := v0
    l0 := l0
    z0 := z + (w.theta l0 - w.theta l)
    psi := ωψ * v0
    trust := SlotAperture.trust (t - center i) * SlotAperture.trust (Ω * v) *
      ∏ j, SlotAperture.trust (y j)
  }

variable (b : Badge)

/-- Slot guard. -/
structure OK : Prop where
  trust : ShadeLE 1 b.trust
  v : ShadeLE |b.v| 2
  r (j) : ShadeLE |b.r j| 0.30

/-- Slot cutoff. -/
def taper : K :=
  b.trust * cap 2.1 2.5 b.v * ∏ j, cap 0.35 0.40 (b.r j)

/-- Slot cutoff for seeds. -/
def glow : K :=
  b.trust * cap 1.5 1.9 b.v * ∏ j, cap 0.10 0.20 (b.r j)

end Badge

end Pen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
