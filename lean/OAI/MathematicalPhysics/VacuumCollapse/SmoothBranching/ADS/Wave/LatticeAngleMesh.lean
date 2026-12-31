module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Palette

/-!
# Meshes for angular synthesis

Reflecting proof (ADS `isynth`).
We use the same meshes for building a nearly isotropic layout
and for reaching angular targets by correction.

* Channel index `m` runs over a range of dyadic widths.
* At each width there are samples indexed by a pitch index `k` (sampling a cosine)
  and azimuthal index `a`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

/-- Tilt quaternion, sending north to (−s, 0, c). Use for c > −1. -/
def Mem.frame [Zoom] (s c : K) : KS3 :=
  let r := K.sqrt ((1+c)/2)
  KSph.toSph (packQ (arr3 0 (-s / (2*r)) 0) r)

namespace Angle

def scaleZ [Zoom] (a : K) (μ : MeasureZ K) : MeasureZ K where
  set := μ.set
  eval := a • μ.eval
  congr e := congrArg (a * ·) (μ.congr e)

variable [Request] [Design] [Block]

/-! ## Angular samples -/

def pitchCount : K := K.floor (mon (-256))

/-- Pitch index mesh, normalized. -/
def pitchZ : MeasureZ K :=
  scaleZ pitchCount⁻¹ (gridBoxZ 0 (pitchCount-1))

/-- Azimuth index mesh, normalized. -/
def spinZ : MeasureZ K :=
  scaleZ turnPeriod⁻¹ (gridBoxZ 0 (turnPeriod-1))

def nodeAvg (f : K → K → K) : K :=
  ∫ᶻ k, (∫ᶻ a, f k a ∂spinZ) ∂pitchZ

/-- Midpoint sample of cosines, omitting a band around the equator. -/
def pitch (k : K) : K :=
  mon 5 + (1 - mon 5) * ((k + 1/2) / pitchCount)

def vert (k : K) : K := if 25 * k < 14 * pitchCount then 0 else 1

def spin (a : K) : K := 2 * K.pi * a / turnPeriod

def rot (k a : K) : KS3 :=
  KS3.az (spin a) * Mem.frame (K.sqrt (1 - pitch k ^ 2)) (pitch k)

def push (k a : K) (ρ : KS2 → K) (x : KS2) : K :=
  ρ (KS2.rotate (rot k a)⁻¹ x)

/-! ## Channels -/

/-- Last channel when d^(1+e) is the minimum width. -/
def last (e : ℝ) : K :=
  K.floor (K.logSize * K.real e / K.log 2)

/-- Channel mesh, *not* normalized. -/
abbrev chanZ (e : ℝ) : MeasureZ K := gridBoxZ 0 (last e)

def dy (m : K) : K := K.exp (m * K.log 2)

def width (m : K) : K := mon 1 / dy m

/-- Satellite flag in corrections. -/
def satellite (m : K) : Bool := decide (last (2*Mem.satGap) < m)

def port (sat : Bool) (m k : K) : Mem.Port where
  ell := if sat then mon 1 else width m
  ts := if sat then (dy m)⁻¹ else 0
  c := pitch k
  vert := vert k

end Angle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
