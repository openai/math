module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Raster
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsTide

/-!
# G palette geometry: putting the sectors together

Warranties for one band of G chords for ADS `dann`.

The main ingredients are

* the ribbons of sectors and the actual calibrated coils;
* a scalloped roof, blended off near the aperture edges;
* movement relative to this roof;
* soft cutoffs and partitions around successive roofs, selectable
  with arbitrarily fine standard slack;
* coverage through these roofs.

We specify the K and rendering properties of this geometry; here
we do not address the programs or seals of the G palettes themselves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc T.Glide DSL

section
variable [Zoom]

/-! ## The roof

As in the D footprints, membership will be insensitive to infinitesimal
changes in these units. -/

/-- Partitions by seat; including partitions at variable tolerance. -/
structure Shades where
  /-- Soft cutoff between two roofs. Arguments thresholds, then Y, x. -/
  screen : ℝ → ℝ → K → K → K
  /-- Angle partition at low depths. -/
  low : Fin 65536 → K → K
  /-- Angle partition to reach nearly to the roof. -/
  high : ℝ → Fin 65536 → K → K

namespace Canopy

variable (p : Pattern) (g : Comb)

/-- Aperture blend. Through AP850 it's fully on. -/
def blend (y : K) : K :=
  if p.b.orient = 1 then 1
  else Signals.fall (p.d.edge p.b 847) (p.d.edge p.b 838) (apGap p.b y)

/-- Scalloped bonus paid near a sector center rather than a gap:
we charge the height *away* from the center. -/
def nick (y : K) : K := blend p y * bend p.b y * g.gap y ^ 2

/-- Test: x under the roof at Y. -/
def Under (u : ℝ) (y x : K) : Prop :=
  Lap p.diam (x + nick p g y) (K.real u * p.diam)

structure Roof : Prop where
  nick_range (y) : nick p g y ∈ Set.Icc 0 (0.004 * p.diam)
  rectangular {y} : ¬ p.d.Ap p.b 835 y → nick p g y = 0
  mono {r t} {y x} : r ≤ t → Under p g r y x → Under p g t y x
  nudge {y x z s r} : Under p g r y x →
    Lap p.diam (s + 10 * p.ℓ * |z - y|) x → Under p g r z s
  turn (r y x) {t} : Turn t → (Under p g r (y + p.b.a * t) x ↔ Under p g r y x)

/-- Screen holomorphic in angular and depth units. -/
structure Shields (r t : ℝ) (f : K → K → K) : Prop where
  lifts : Lifts (Function.uncurry f)
  hol (y x) : Hol (Function.uncurry f) (disc p.fee y ×ˢ disc (2 * p.fee) x)
  range (y x) : f y x ∈ Set.Icc 0 1
  turn (y x) {z} : Turn z → f (y + p.b.a * z) x = f y x
  one {y x} : Under p g r y x → f y x = 1
  zero {y x} : ¬ Under p g t y x → f y x = 0

/-- Angle-only weights. -/
structure Tints (f : Fin 65536 → K → K) : Prop where
  uniform (i) : UniformZ p.fee (f i)
  range (i y) : f i y ∈ Set.Icc 0 1
  turn (i y) {t} : Turn t → f i (y + p.b.a * t) = f i y

  sum {y} : p.d.Ap p.b 860 y → ∑ i, f i y = 1
  ap {i y} : f i y ≠ 0 → p.d.Ap p.b 855 y

end Canopy

/-! ## Album -/

namespace Picture

variable (p : Picture)

def taper : Taper K := ⟨-0.2 * p.diam, -0.1 * p.diam⟩

/-- A convenient gear for reading off most wing properties. It is
intentionally not valid year gear (e.g. it has no high stitch). -/
def gear : Stave.Gear where
  tiled := false
  port := 0.01
  ratio := 0
  b := 2.01 * p.fee
  η := 1000 * p.cost
  cost := 0
  offset := 0
  cap := 0
  pitch := 0
  stitch := 0

/-- Data completing a picture's layout. -/
structure Album (_p : Picture) where
  ribbon : Fin 65536 → Ribbon K
  chord : Fin 65536 → K → Chord K
  comb : Comb
  shades : Shades

namespace Album
variable {p : Picture} (a : Album p)

abbrev Under := Canopy.Under p.toPattern a.comb

variable [Camera]

/-- The spindle as a coil. -/
def coil (i : Fin 65536) : Coil where
  toPattern := p.toPattern
  ribbon := a.ribbon i
  k := p.k i
  roof := true
  scale := 1
  mz := 1
  ratio := 0
  mesh := 1
  taper := p.taper
  rev := false
  spindle := p.spindle i
  chord := a.chord i

structure Geometry : Prop where
  comb : a.comb.Good p.toPattern 827
  spacing : a.comb.v ∈ Set.Icc (0.125 * p.ℓ) (0.15625 * p.ℓ)

  layout : a.comb.Displays p.toPattern (fun _ => True) (fun _ => false) a.ribbon
  tuned (i) : (a.coil i).Tuned
  fits (i) : (a.coil i).Fits p.gear
  renders (i) : (p.spindle i).Renders (p.spool i)
  west (i) : (a.ribbon i).west = false
  east (i) : (a.ribbon i).east = false

/-- Full illumination of a point q of the pocket chart.
The displayed chord may use a different turn in Y. -/
structure Covers (i : Fin 65536) (q : Vec K) (d : Coord K) : Prop where
  pos : (a.coil i).wing.chart.pos d = p.b.pocketChart q
  play : ∃ t, Turn t ∧ (p.spindle i).play d = ![q 0, q 1, q 2, q 3 + p.b.a * t]
  light : (p.spindle i).wing.chart.light d = 1
  canvas : (p.spindle i).wing.canvas d = 1
  shine : (p.spindle i).wing.shine d.1 = 1

/-- Coverage using angles chosen for the low levels. -/
structure ReachesLow : Prop where
  tints : Canopy.Tints p.toPattern a.shades.low
  cover {i y} : a.shades.low i y ≠ 0 → ∀ q : Vec K, LapEq p.ℓ y (q 3) →
    q 2 ∈ Set.Icc (-0.02 * p.diam) (0.7 * p.diam) →
    ∃ d, a.Covers i q d ∧
      (a.coil i).crest d.1 ∈ Set.Icc 0.01 0.85 ∧
      d.2 ≤ -0.2 * p.ℓ

/-- Coverage with standard roof slack. -/
structure ReachesHigh (e : ℝ) : Prop where
  tints : Canopy.Tints p.toPattern (a.shades.high e)
  cover {i y} : a.shades.high e i y ≠ 0 →
    ∀ r ∈ Set.Icc (1 : ℝ) 1.2, ∀ q : Vec K, LapEq p.ℓ y (q 3) →
    0.05 * p.diam ≤ q 2 → a.Under r (q 3) (q 2) →
    ∃ d, a.Covers i q d ∧
      (a.coil i).crest d.1 ∈ Set.Icc 0.04 (K.real (r + e))

/-- Primitive lit-point claims for this sector geometry. -/
structure Look (i : Fin 65536) : Prop where
  range {x} : Lamp (a.coil i).wing x →
    p.b.level x ∈ Set.Icc (-0.2 * p.diam) (2.01 * p.diam)
  admit {x} : Lamp (a.coil i).wing x → p.d.Admit p.b 820 x
  canvas {d : Coord K} : 0 < (a.coil i).wing.shine d.1 →
    0 < (a.coil i).wing.chart.light d →
    -0.1 * p.diam ≤ p.b.level ((a.coil i).wing.chart.pos d) →
    (a.coil i).wing.canvas d = 1
  hinge {l} : 0 < (a.coil i).wing.shine l →
    let h := p.d.χ * p.ℓ
    (∀ s, (a.coil i).wing.hinge (l, s) = Signals.rise (-h) h s) ∧
    (∀ s ∈ Set.Icc (-h) h, (a.coil i).wing.canvas (l, s) = 1)

  pad {q q' : Vec K} : q ∈ p.b.pocketBand → q' ∈ p.b.pocketBand →
    High (2 * p.fee) (q' 2 - q 2) → High p.fee (q' 3 - q 3) →
    High 0 ((a.coil i).wing.chart.pad (p.b.pocketChart q') -
      (a.coil i).wing.chart.pad (p.b.pocketChart q))

/-- Roof stability. -/
structure Propels (i : Fin 65536) : Prop where
  apex {d y r} : 0 < (a.coil i).wing.chart.light d →
    let x := (a.coil i).wing.chart.pos d
    Sight p.b x y → Lap 1 ((a.coil i).crest d.1) (K.real r) →
    a.Under r y (p.b.level x)
  depth {x x'} : Swoop (a.coil i).wing x x' →
    Lap p.diam (p.b.level x') (p.b.level x) ∧
    (p.b.level x ≤ 1e-7 * p.diam → p.b.level x' ≤ p.b.level x)
  carry {x x' y y' r} : Swoop (a.coil i).wing x x' →
    Sight p.b x y → Sight p.b x' y' →
    a.Under r y (p.b.level x) → a.Under r y' (p.b.level x')

structure Valid : Prop extends a.Geometry where
  roof : Canopy.Roof p.toPattern a.comb
  screen {r t} : r < t → Canopy.Shields p.toPattern a.comb r t (a.shades.screen r t)
  low : a.ReachesLow
  high {e} : 0 < e → a.ReachesHigh e
  look (i) : a.Look i
  propels (i) : a.Propels i

end Album
end Picture

end

class CanopyTheory : Prop where
  album : ∀ [Camera] [Zoom] {p : Picture} (a : p.Album),
    p.Ready → a.Geometry → ∃ a : p.Album, a.Valid

class CameraLaw [Camera] : Prop where
  album : ∀ [Zoom] (p : Picture), p.Ready → ∃ a : p.Album, a.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
