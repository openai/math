module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Legacy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Persistence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Aurora.GeoAurora

/-!
# Charts to carry back the photon geometry

For ADS `roptic`, anchor normalization, and `rattach`, chamber clocks.
Coordinates used to give the compact iteration its outside metric will
*also* be used to transplant the photon geometry (particularly its
canonical coordinates). Here is that chart information near the photon
band.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc
open scoped ContDiff Matrix

variable [Request] [Design] [Block]

/-- The compact short step should now be `2π/slow`. One such step
in chamber coordinates gives a time advance and rotation in un-screwed
coordinates. -/
def watch [Bell] [G.Outer] [UIdx] : HarborClock where
  a := (2 * Real.pi / Bell.slow) / (G.Outer.short / m)
  b := -G.Outer.angle / (2 * Real.pi / Bell.slow)
  mass := G.Outer.mass

/-- Shift in time and longitude, in the photon band.
Adds to compact BL-type coordinates to recover circular coordinates.
Function of radius and latitude only. -/
class Tack [Request] [Design] [Block] where
  wr : Hy (ℝ × ℝ → ℝ × ℝ)

variable [Bell] [AlmanacTables] [Morn] [Shed] [Tack]

section Real
variable [UIdx]

namespace Tack

def band : Set (ℝ × ℝ) :=
  {p | |p.2| ≤ 1.545 ∧ (p.1 - 3) / photonWidth ∈ Set.Icc 0.048 1.06}

def boost (y : ℝ) : ℝ := Morn.heightR (Ax.unit 0 y)

def send (a b : ℝ) (q : V 4) : V 4 :=
  let s := wr (q 2, q 3)
  vec4 (q 0 / a + s.1) (q 1 - b * q 0 + s.2) (q 2 - boost (q 3)) (q 3)

/-- Outer metric in compact round coordinates, Cartesian. -/
def core [G.Outer] (x : V 4) : Mat 4 4 :=
  (Real.cos (m * Ax.srad x) ^ 2)⁻¹ • G.Outer.g (m • x)

structure RealSpec [G.Outer] : Prop where
  smooth : ∀ p ∈ band, ContDiffAt ℝ ∞ wr p
  shed : ∀ q : V 4, (q 2, q 3) ∈ band → Ax.polar q ∈ Shed.bay →
    Coord.pullback Ax.polar Shed.g q =
      Coord.pullback (send watch.a watch.b) (Coord.pullback Ax.polar core) q

end Tack
end Real

namespace Port

variable [Zoom] (p : Port)

def band : Set (K × K) :=
  {q | |q.2| ≤ 1.545 ∧ (q.1 - 3) / p.s ∈ Set.Icc 0.048 1.06}

def boost (y : K) : K := p.height (AxK.unit 0 y)

/-- Always take a shadow, even at startup. -/
def wr : K × K → K × K :=
  shadowZ _ _ (p.atWorld Tack.wr)

def send (a b : K) (q : KV 4) : KV 4 :=
  let s := p.wr (q 2, q 3)
  vec4 (q 0 / a + s.1) (q 1 - b * q 0 + s.2) (q 2 - p.boost (q 3)) (q 3)

end Port

variable [G.Aurora]

/-- Stationary comparison metric in polar compact coordinates.
Pull through unrounding and uncircularizing. -/
def bright : Pot :=
  chart (standard.send 1 0) G.Aurora.round

class Tack.Tied [G.Outer] : Prop where
  raw : Ev RealSpec
  tame : TameZ wr standard.band
  hol : ∀ q ∈ standard.band, Hol standard.wr (disc width q)
  small : ∀ q ∈ standard.band, Price (2 * T.hVal) (standard.wr q)
  baseline : ∀ r, (r,0) ∈ standard.band → standard.wr (r,0) = 0
  height : G.Aurora.height = Morn.height
  lifts : LiftsOn bright Legacy.day
  clear : ∀ q ∈ Legacy.day, Hol bright (disc width q)
  symm : ∀ q ∈ Legacy.day, (bright q).IsSymm
  static : ∀ q ∈ Legacy.day, ∀ t φ, bright (vec4 t φ (q 2) (q 3)) = bright q
  continuation : ∀ q ∈ Legacy.day,
    Price (Morn.toll - 10 * width) (bright q - chart AxK.polar Morn.early q)

/-- The shelter, unlike the exterior donor, has already been put
in the compact iteration. We need it persistently. -/
class Shed.Mature : Prop where
  stable : Persists (fun p => p.Safe)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor
