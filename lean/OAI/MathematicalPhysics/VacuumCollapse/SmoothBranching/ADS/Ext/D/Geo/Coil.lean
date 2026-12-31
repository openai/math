module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Chord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveLaw

/-!
# A coil of short chords

Vocabulary for ADS dann. Putting optical sectors of one color into
a chart, together with warp and aperture conventions worth keeping
track of in using the effective kernels.

* Input: `Pattern` (annulus, geometric units, etc.), pitch coefficient,
  widely spaced sector centers (`Ribbon`), pulse/tiling/scaling settings,
  plus taper and a reversal bit.
* Output: a `Spindle`. Its wing is calibrated for an indicated multiple
  of the nominal Cartesian metric.
* Look also inside the spindle: a `Chord` for each center. Thus actual
  parabolic, pitch, etc. laws in each sector.
* Narrow positive pulses, with wider footprints for markers even
  outside actual play. We specify exact pulses on the natural short
  windows and that off those windows the light vanishes.
* Besides the usual widths, we want to play past this palette,
  sometimes at frequencies not that large compared to these widths.
  We also specify a sharper width in just the slope variable.
* Allow retaper and mirror (the latter for reversal). This enables
  comparing different-year stories without rounding ambiguities.

We do this in the zoom field and also ask for a raw renderer.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc T.Glide DSL

/-! ## Settings -/

/-- A ribbon of sectors. End flags for moving a switch
in an extreme sector toward left or right. -/
structure Ribbon (R : Type) where
  first : R
  step : R
  count : R
  west : Bool
  east : Bool

/-- Depth taper thresholds (in pocket units). -/
structure Taper (R : Type) where
  lo : R
  hi : R

/-- Settings to wind one coil, besides taper, reversal, and
the shared geometry. -/
structure Thread (R : Type) where
  ribbon : Ribbon R
  /-- Pitch coefficient. -/
  k : R
  /-- Use G launch thresholds. -/
  roof : Bool
  /-- Unit rescaling (before squaring): 1 if preparing for a
  nominal metric in pocket units; pocketUnit for unscaled. -/
  scale : R
  /-- Longitude order for rounding. -/
  mz : R
  ratio : R
  /-- Mesh frequency proxy. -/
  mesh : R

section
variable {R : Type} [Field R]

def Ribbon.last (r : Ribbon R) : R := r.first + (r.count - 1) * r.step

def Taper.mid (t : Taper R) : R := (t.lo + t.hi) / 2

end

variable [Zoom]

namespace Ribbon

/-- Center in lattice (using an integer in the zoom field). -/
def Center (r : Ribbon K) (y : K) : Prop :=
  ∃ i, IntK i ∧ 0 ≤ i ∧ i < r.count ∧ y = r.first + i * r.step

open Classical in
def side (r : Ribbon K) (y : K) : K :=
  if r.west ∧ y = r.first then -1 else if r.east ∧ y = r.last then 1 else 0

/-- A sparse ribbon in one turn, stepping by a period submultiple. -/
structure Good (r : Ribbon K) (p : Pattern) : Prop where
  spacing : 1000 * p.ℓ ≤ r.step
  divides : IntK (p.b.a * (2 * K.pi) / r.step)
  count_int : IntK r.count
  count_nonneg : 0 ≤ r.count
  count_le : r.count * r.step ≤ p.b.a * (2 * K.pi)
  pocket {y} : r.Center y → p.b.Pocket (y / p.b.a)

structure Renders (r : Ribbon K) (d : Hy (Ribbon ℝ)) : Prop where
  first : Reads r.first d.first
  step : Reads r.step d.step
  count : Reads r.count d.count
  west : Reads r.west d.west
  east : Reads r.east d.east

end Ribbon

/-- Modest taper range compared with lowest positive seat. -/
structure Taper.Good (t : Taper K) (p : Pattern) : Prop where
  lo : -0.2 * p.diam ≤ t.lo
  gap : t.lo < t.hi
  hi : t.hi ≤ 1e-8 * p.diam

/-- Fee for full-width pulses (includes depth taper). -/
def Taper.Clear (t : Taper K) (p : Pattern) (w : ℝ) : Prop :=
  2 * p.fee ≤ w ∧ Low w (t.hi - t.lo)

structure Taper.Renders (t : Taper K) (d : Hy (Taper ℝ)) : Prop where
  lo : Reads t.lo d.lo
  hi : Reads t.hi d.hi

structure Thread.Good (s : Thread K) (p : Pattern) : Prop where
  ribbon : s.ribbon.Good p
  k : s.k ∈ Set.Icc 0 5
  scale : Pos (10 * p.cost) s.scale
  mz_ge : 1 ≤ s.mz
  mz : Price (-p.fee) s.mz
  int_mz : IntK s.mz
  mesh : 1 ≤ s.mesh

structure Thread.Renders (s : Thread K) (d : Hy (Thread ℝ)) : Prop where
  ribbon : s.ribbon.Renders d.ribbon
  k : Reads s.k d.k
  roof : Reads s.roof d.roof
  scale : Reads s.scale d.scale
  mz : Reads s.mz d.mz
  ratio : Reads s.ratio d.ratio
  mesh : Reads s.mesh d.mesh

/-! ## Markers

Launch thresholds C,M are for **crest relative to depth unit**.
Only the taper tests the actual depth along the ray.
-/

namespace Signals

def rise (a b x : K) : K := K.smoothTransition ((x - a) / (b - a))

def fall (a b x : K) : K := 1 - rise a b x

/-- Fine relative margin at the deep end of a chord family. -/
def fuzz : K := (2 ^ (10240 : ℕ) : K)⁻¹

variable (roof : Bool)

def C : K := if roof then 1e-4 else 1e-6

def M : K := if roof then 2 else 1

def beam (v : K) : K :=
  rise (0.9 * C roof) (C roof) v *
  fall (M roof) (M roof + 0.5 * fuzz) v

def shell (v : K) : K :=
  rise (0.8 * C roof) (0.9 * C roof) v *
  fall (M roof + 0.5 * fuzz) (M roof + fuzz) v

def seat (v : K) : K :=
  rise (0.5 * C roof) (0.8 * C roof) v *
  fall (M roof + fuzz) (M roof + 2 * fuzz) v

def canvas (t : Taper K) (v x : K) : K := shell roof v * rise t.mid t.hi x

def light (t : Taper K) (v x : K) : K := seat roof v * rise t.lo t.mid x

def switch (p : Pattern) (s : Thread K) (y v : K) : K :=
  s.ribbon.side y * p.ℓ * K.sqrt (0.98 / bend p.b y) /
    (p.start y s.k 3) * rise 0.990 0.995 v

def half (p : Pattern) : K := p.d.χ * p.ℓ

end Signals

/-! ## Coil -/

/-- Chord-certified geometry for one spindle.
`rev` means place the spindle mirrored by annulus reversal;
`spindle.play` is always the **pre-reversal** pocket point. -/
structure Coil extends Pattern, Thread K where
  taper : Taper K
  rev : Bool
  spindle : Spindle K
  chord : K → Chord K

namespace Coil

variable (c : Coil)

abbrev wing := c.spindle.wing

abbrev Center (y : K) := c.ribbon.Center y

abbrev Pure (l : Launch K) : Prop := ∃ y, c.Center y ∧ c.pure y l

abbrev Wavy (a : Coord K) : Prop := ∃ y, c.Center y ∧ c.wavy y a

def place (u : Vec K) : Vec K := if c.rev then T.Glide.flip u else u

def pocket (a : Coord K) : Vec K := c.place (c.spindle.play a)

def cart (a : Coord K) : Vec K := c.b.pocketChart (c.pocket a)

def depth (a : Coord K) : K := c.spindle.play a 2

def crest (l : Launch K) : K := c.spindle.crest l / c.diam

def switch (l : Launch K) : K :=
  Signals.switch c.toPattern c.toThread (c.spindle.center l) (c.crest l)

def offset (a : Coord K) : K := a.2 - c.switch a.1

structure Labels (y : K) (l : Launch K) : Prop where
  center : c.spindle.center l = y
  crest : c.spindle.crest l = (c.chord y).crest y l
  azim : c.spindle.azim l = (c.chord y).q
  tilt : c.spindle.tilt l = (c.chord y).tilt

structure Placement (y : K) (a : Coord K) : Prop where
  play : c.spindle.play a = (c.chord y).pos a
  pos : c.wing.chart.pos a = c.cart a
  w (z) : c.wing.w z a = (c.scale ^ 2)⁻¹ • (c.chord y).w a
  pol (z) : c.wing.pol z a = c.scale⁻¹ • (c.chord y).pol a
  slope : c.wing.warp.slope a = (c.chord y).τ a / (1000 * c.ℓ)

open Signals in
/-- Pulse prescription. Even dim positive light identifies a sector. -/
structure Lit : Prop where
  pure {l} : 0 < c.wing.shine l → c.Pure l
  wavy {a} : 0 < c.wing.chart.light a → c.Wavy a
  beam {l} : c.Pure l → c.wing.shine l = beam c.roof (c.crest l)
  canvas {a} : c.Wavy a →
    c.wing.canvas a = canvas c.roof c.taper (c.crest a.1) (c.depth a)
  light {a} : c.Wavy a →
    c.wing.chart.light a = light c.roof c.taper (c.crest a.1) (c.depth a)

  hinge {a : Coord K} : c.Pure a.1 →
    let h := half c.toPattern
    c.wing.hinge a = rise (-h) h (c.offset a)
  plus {a : Coord K} : c.Pure a.1 →
    let h := half c.toPattern
    c.wing.warp.plus (c.wing.warp.bend a) = fall h (2*h) (c.offset a)
  minus {a : Coord K} : c.Pure a.1 →
    let h := half c.toPattern
    c.wing.warp.minus (c.wing.warp.bend a) = rise (-(2*h)) (-h) (c.offset a)

/-- Calibration on the whole short windows, not just bright parts. -/
structure Signature (a : Coord K) : Prop where
  wq : Wing.pair (c.wing.w 0 a) (c.wing.q a.1) =
    c.wing.warp.g (c.wing.warp.bend a)
  wp : Wing.pair (c.wing.w 0 a) (c.wing.p a.1) =
    c.wing.warp.slope a * c.wing.warp.g (c.wing.warp.bend a) -
      c.wing.leg (c.wing.warp.bend a)

/-- Pocket-unit slide which is an integer number of time and
longitude periods in Cartesian units. -/
def Period (t z : K) : Prop :=
  IntK (t * c.b.pocketUnit * c.b.red / (2 * K.pi)) ∧
  IntK (z * (c.b.pocketUnit / 3) * c.mz / (2 * K.pi))

/-- Some exact sector structure for shifts, including for the
warp in arbitrarily remote parts of a ruling. -/
structure Coherent (y : K) : Prop where
  knit : ∃ M : KMat 3 3, ∀ l, c.pure y l → c.wing.knit l = M.mulVec l
  fine : ∃ v : Launch K, ∀ l, c.pure y l → c.wing.fine l = dotProduct v l
  knit_period {l t z} : c.pure y l → c.Period t z →
    ∀ i, IntK (c.wing.knit (l + (c.chord y).shift t z) i - c.wing.knit l i)
  mask_period {l t z} : c.pure y l → c.Period t z →
    ∀ r, IntK (c.wing.mask c.ratio r (l + (c.chord y).shift t z) - c.wing.mask c.ratio r l)

  slope {a : Coord K} : c.pure y a.1 → ∀ t z,
    c.wing.warp.slope ((c.chord y).slide t z a) = c.wing.warp.slope a
  g {a : Coord K} : c.pure y a.1 → ∀ t z,
    c.wing.warp.g ((c.chord y).slide t z a) = c.wing.warp.g a
  leg {a : Coord K} : c.pure y a.1 → ∀ t z,
    c.wing.leg ((c.chord y).slide t z a) = c.wing.leg a

/-! ## Widths, gear and combined certificate -/

/-- Small overhead paid on width and taper width. -/
def slack : ℝ := 1e8 * c.buffer

def Clear (w : ℝ) : Prop := c.taper.Clear c.toPattern (w - c.slack)

/-- Compatible gear. Chart conditioning and screen prices
can use a much smaller fee than full regularity. We don't
require a stitch gap for this condition. -/
structure Fits (r : Stave.Gear) : Prop where
  tiled : r.tiled = false
  ratio : r.ratio = c.ratio
  stitch : ExactPrice (-r.stitch) c.mesh
  fee : c.Clear r.b
  η : 1000 * c.cost ≤ r.η
  warp : 0 ≤ r.cost
  offset : 0 ≤ r.offset
  port : r.port ≤ 1/10

/-- One-variable slope widths, including a cheaper width for warp. -/
structure Fine : Prop where
  slope (a) : ExactPrice (-c.fee) (difZ c.wing.warp.slope a (0, 1))
  g (l) : UniformZ c.slack (fun y => c.wing.warp.g (l, y))
  plus (l) : UniformZ c.slack (fun y => c.wing.warp.plus (l, y))
  minus (l) : UniformZ c.slack (fun y => c.wing.warp.minus (l, y))
  light {w} : c.Clear w → ∀ l, UniformZ (w - 2 * c.fee)
    (fun y => c.wing.chart.light (c.wing.warp.unbend (l, y)))

  crisp (l) :
    UniformZ 0 (fun y => c.wing.warp.g (l, y)) ∧ UniformZ 0 (fun y => c.wing.leg (l, y))
  g_price (l) {y} : Price 0 y → Price (-c.slack) (c.wing.warp.g (l, y))
  leg_price (l) {y} : Price 0 y → Price (-c.slack) (c.wing.leg (l, y))
  joint :
    UniformZ (2 * c.fee) c.wing.warp.g ∧
    UniformZ (2 * c.fee) c.wing.leg
  sensitive (a) : 0 < difZ c.wing.warp.g a (0, 1) ∧
    ExactPrice 0 (difZ c.wing.warp.g a (0, 1))
  g_sec {a b : Coord K} {r : ℝ} : 0 ≤ r →
    High (2 * c.fee + r) (a.1 - b.1) → High r (a.2 - b.2) →
    High r (c.wing.warp.g a - c.wing.warp.g b) ∧
    High r (difZ c.wing.warp.g a (0, 1) - difZ c.wing.warp.g b (0, 1))
  slope_sec {a b : Coord K} {r : ℝ} : 0 ≤ r →
    High (2 * c.fee + r) (a.1 - b.1) → High (c.fee + r) (a.2 - b.2) →
    High r (c.wing.warp.slope a - c.wing.warp.slope b) ∧
    High (-c.fee + r) (difZ c.wing.warp.slope a (0, 1) - difZ c.wing.warp.slope b (0, 1))

structure Displays (w : ℝ) : Prop where
  play : UniformZ w c.spindle.play
  center : UniformZ w c.spindle.center
  crest : UniformZ w c.spindle.crest
  azim : UniformZ w c.spindle.azim
  tilt : UniformZ w c.spindle.tilt

def model (x : Vec K) : Mat K :=
  (c.scale / c.b.pocketUnit) ^ 2 • c.b.gCart x

structure Tuned : Prop where
  pattern : c.toPattern.Valid
  thread : c.toThread.Good c.toPattern
  taper : c.taper.Good c.toPattern
  safe {y} : c.Center y → (c.chord y).Safe c.toPattern y c.k

  chart_legal : c.wing.chart.Legal
  support {x : Vec K} : ¬ Price 0 (x 1) ∨ ¬ Price 0 (x 2) →
    c.wing.chart.pad x = 0 ∧ (∀ j, c.wing.chart.back j x = 0 ∧ c.wing.chart.share j x = 0)
  warp_legal : c.wing.warp.Legal c.wing.chart
  plain : c.wing.Plain
  q (l) : c.wing.q l = c.scale ^ 2 • calibrateQ c.ℓ
  p (l) : c.wing.p l = c.scale ^ 2 • calibrateP c.d.χ c.ℓ
  u (z l) : c.wing.u z l = c.scale ^ 2 * l 0

  first : c.spindle.first = c.ribbon.first
  step : c.spindle.step = c.ribbon.step
  labels {y l} : c.Center y → c.pure y l → c.Labels y l
  place {y a} : c.Center y → c.wavy y a → c.Placement y a
  lit : c.Lit
  signature {a} : c.Wavy a → c.Signature a
  coherent {y} : c.Center y → c.Coherent y

  legal {r g} : c.Fits r →
    (∀ x, Stave.Bright (c.wing.chart.pad x) → g x = c.model x) →
    c.wing.Legal r g
  quality {r} : c.Fits r → ∀ (ρ : Type) [Finite ρ],
    Wing.Quality r (fun _ : ρ → K => c.wing)
  chart {w} : c.Clear w → ∀ (ρ : Type) [Finite ρ],
    DSL.Chart.Quality w (1000 * c.cost) (fun _ : ρ → K => c.wing.chart)
  displays {w} : c.Clear w → c.Displays w
  fine : c.Fine

end Coil

/-- Sufficient joint compatibility data (between tapers
and reversals). -/
structure Coil.Partners (c d : Coil) : Prop where
  chord : c.chord = d.chord
  warp : c.wing.warp = d.wing.warp
  leg : c.wing.leg = d.wing.leg
  fine : c.wing.fine = d.wing.fine
  knit : c.wing.knit = d.wing.knit

structure JointCoil (p : Pattern) (s : Thread K) where
  spindle : Taper K → Bool → Spindle K
  chord : K → Chord K

namespace JointCoil

def coil {p : Pattern} {s : Thread K} (c : JointCoil p s) (t : Taper K) (e : Bool) : Coil :=
  ⟨p, s, t, e, c.spindle t e, c.chord⟩

structure Tuned {p : Pattern} {s : Thread K} (c : JointCoil p s) : Prop where
  tune {t : Taper K} : t.Good p → ∀ e, (c.coil t e).Tuned
  partners {t t' : Taper K} : t.Good p → t'.Good p → ∀ e e', (c.coil t e).Partners (c.coil t' e')

end JointCoil

/-- Real procedure to make a spindle. -/
structure CoilRenderer where
  wind : Ann ℝ → Dial ℝ → ℝ → Thread ℝ → Taper ℝ → Bool → Spindle ℝ

def CoilRenderer.Valid (r : CoilRenderer) : Prop :=
  ∀ [Zoom] {p : Pattern} {s : Thread K},
    p.Valid → s.Good p →
    ∀ {b : Hy (Ann ℝ)} {d : Hy (Dial ℝ)} {l : Hy ℝ} {h : Hy (Thread ℝ)},
      p.b.Link b → Reads p.d d → Reads p.ℓ l → s.Renders h →
      ∃ c : JointCoil p s, c.Tuned ∧ ∀ {t : Taper K} {u : Hy (Taper ℝ)},
        t.Good p → t.Renders u → ∀ e : Bool,
        (c.spindle t e).Renders (r.wind b d l h u e)

class Stubs : Prop where
  renderer : ∃ r : CoilRenderer, r.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
