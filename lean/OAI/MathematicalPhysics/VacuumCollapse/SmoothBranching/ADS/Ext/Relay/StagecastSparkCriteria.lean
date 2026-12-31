module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastSnug
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Tabs.BinderPassportTabs

/-!
# Fitting geometry together

Angular and pose criteria on the input side of the lens and chart
machinery, for making the exterior WKB pens work jointly.

Talk here of geometry and rates is specifically about **feeding** the
terminal kernel grammar: geometric input to sustain the regime where
the grammar works. Not the actual elimination, nor spatial movement
of errors nor control of tracer optics on the whole exterior.

## Orientation

See ADS `breact`, particularly "Replacing a congruence by optical
patches" and the tiled pencils hypothesis; applications. Also `bchirp` on transmission. A few
translations:

* A **pen** is like waves of a color (one piece of the writing
  apparatus). Can be using tile strips. **Stave** for the recorded
  geometry; includes two wings for apertures (e.g. working with a
  partner); accompanying mast for the tile characters. See
  `B.Stave.Core` for the frequencies/paths/offsets in detail. Each
  wing has a chart with three launch labels and an affine parameter.
* Speed: pair phase frequency with velocity, to check clearance
  against a faster ruling. We often call that ruling *earlier*
  (as in eliminated earlier). For hard waves, do this for the
  patch frequency, through the offset band. For tile phase, do
  this in the strong-clearance case only; with weak clearance the
  tile phase may propagate.
* A pose test puts a rate condition along a path through
  spacetime and spectator parameters. We can even use sharp path
  families to get better-than-isotropic estimates; see
  `R.Silo.Binder.Passport.Tabs` for the tests. Here: movement
  through the valuation-positive disk `delta` in zoom space;
  on a path the coefficient is to be an arc; for speed at a
  bright encounter we also need firm price (relative variation of
  valuation higher than a bandwidth w). This can be a challenge:
  speed can be tiny from near-parallelism, and this is also where
  variation can be especially costly.

Here `Costume`: the pre-stave instructions, using `Half` for
each of two wings. Including the **shots**, even data on displaced
rulings, these are forward-chart data. Gear dictates budgets.

* Assume `Entry` (quality, prices of the input). In `Entry` also, the
  resulting stave/mast are to have the usual quality and formulas. This
  separates off the details of constructing one such pen.
* For each ordered pair under consideration, `Paired`: current
  pen C against a wing E. The `Bond` declares whether to rely on
  weak clearance, and how to roll the tile in E-labels then. On
  shots, use geometry amounts `time`, `dir` for time component and
  normalized heading; `gradient`, `norm` for tile covector
  (unscaled) and its square; `ring`, `chime` for angular pairing
  and tile pairing. The tests on the pair are at snapshot points;
  no derivative or arc test here other than joint width of the
  proposed roll.
* For each pose, varying snapshots of the same. `Charged`: arc
  position probe; lifting through markers (including somewhat
  nearby challenges); value tests on shot geometry along the
  probe. `Place` for a lifted path through the haze (margin
  marker), following shot fields even in displaced tests
  (`Hazy`); can impose a stamp (e.g. arc of coordinates).
  `Synced`: pairwise tests also along such lifted paths, on
  geometry amounts and slip.

Conclusion (`Spark.Theory`): pass the unary and binary pose
admission criteria of `Tabs` (`solo`, `cross`). Also automatic
pose criteria:

* `charged`, `synced`: isotropic probes at reduced rates.
  Geometry fee `h` abstracts a cheap width threshold. Pay with
  ample reserve for geometry calculations and budget separately
  for frequency bandwidths. This needn't spend the large width of
  the final quality test (gear b).
* `single`, `double`: echoes (exact shifts on the input side).

## Strong and weak clearance

* In the strong case use center pairings (`ring`, `chime`).
  Budgets are small against pitch; for hard speed through the band
  the displacement is a small perturbation.
* In the weak case we require near coincidence of normalized
  headings at encounters, to high precision (`Weak`). For hard
  speed use the `Lens` mechanism for resolving tiny angles. Leading
  speed is quadratic in displacement times `separation` times
  change-of-speed factor (including E's rate). Thus one tests
  *mismatch squared geometry*, not speed itself; it's a snapshot
  condition on a single wing at a time.
* Along a pose it suffices to test firm prices of those ingredients
  (`Cut`, `Sync`). With zero bandwidth request: just valuation
  unchanged (`Certain`); and then an arc with such pricing
  automatically makes the relative test. Speed itself needs arc
  through a displaced interaction, using pose lifting on both C
  and E; it's crucial this works without asking the pose value
  tests on mismatch etc. also at the displaced position.
* Clearance also needs to hold up well to local motion away from
  the pose. Use the `Sound` and `Lens` results: we can use the same
  angular tests (`Paired`) to get offset and snapshot control.

## Twist

In the weak case a tile harmonic may be carried a long way along E.
Rather than Taylor expansions to pass across drift, insist on
a criterion of carrying by multiplication. At a riding point the
mast marker is high; make sure this persists across any haul (to
another bright point of the same E ruling). Require a roll (phase
in terms of E labels) such that through the C marker, slip (C tile
phase minus roll) is high-priced modulo integers. Then:

* Each tile harmonic at the end is its value at the start times
  an endpoint factor and a starting point factor. Indeed roll
  doesn't change (shared E labels); use slip waves for the factors.
* These factors can extend to coefficient fields (grammar-ready
  `Cue`). On spacetime: taper with C marker and also through E's
  haze marker; use all decoding branches (require congruence of
  roll on overlaps in use). On poses: lift back through markers and
  use stamped slip agreement (slip an arc); the nearest integer
  can't then change, so we have arc of the harmonic too. The
  congruence is a snapshot condition through **all** relevant
  lifts, but the arc test needn't worry about jumps of lifts if
  stamps exclude them.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc DSL Stave Wing Silo
open scoped Matrix
variable [Zoom]

/-! ## Forward geometry -/

namespace Lens.Shot

/-- Gradient of the tile function in spacetime, before scaling by
the period or orientation sign. -/
def gradient (f : Shot K) (a : Coord K) : K4 :=
  ((f.core a)⁻¹)ᵀ *ᵥ fun j => difZ f.tile a.1 (unit j).1

/-- Its square in the inverse metric. -/
def norm (f : Shot K) (a : Coord K) : K :=
  f.gradient a ⬝ᵥ ((f.g (f.chart.pos a))⁻¹ *ᵥ f.gradient a)

/-- Time component and normalized direction. -/
def time (f : Shot K) (a : Coord K) : K := f.head 0 a 0
def dir (f : Shot K) (a : Coord K) : K4 := (f.time a)⁻¹ • f.head 0 a

/-- Angle against another ruling. Used at a common spacetime point. -/
def ring (f g : Shot K) (a b : Coord K) : K :=
  f.dir a ⬝ᵥ (f.g (f.chart.pos a) *ᵥ g.dir b)

/-- Angle against a tile. -/
def chime (f g : Shot K) (a b : Coord K) : K :=
  f.gradient a ⬝ᵥ g.dir b

end Lens.Shot

namespace Spark
variable {ρ : Type}
local notation "V" => (ρ → K)

abbrev Cell (ρ : Type) := Costume (ρ → K)

/-! ## Entry criteria -/

/-- Wave clearance ingredients from one wing, in any snapshot. -/
structure Weights (h : ℝ) (short : Bool) (f : Half K) : Prop where
  time {a} : Bright (f.light a) → Low h (f.shot.time a)
  norm {a} : Bright (f.mark short a) → Low h (f.shot.norm a)

/-- Markers on the cylinder of a wing. Use `haze` as a margin marker,
carried also in pairings, including where light or mark might go dark.
For the untiled case the intent is `mark = 0`. -/
structure Trim (short : Bool) (f : Half K) : Prop where
  light : Hammock.Coats f.win f.light
  mark : Hammock.Coats f.win (f.mark short)
  haze : Hammock.Coats f.win (f.haze short)
  of_light {a} : 0 < f.light a → f.haze short a = 1
  of_mark {a} : 0 < f.mark short a → f.haze short a = 1
  ink {a} : Bright (f.haze short a) → 9/10 ≤ f.ink a
  glue {a b} : f.win.pos a = f.win.pos b → Bright (f.haze short a) →
    Bright (f.haze short b) → f.light a = f.light b ∧ f.mark short a = f.mark short b

/-- Entry criteria on a wing. Mesh scaling costs stitch but its
determinant distortion should still be cheap. -/
structure Escort (h : ℝ) (r : Gear) (short : Bool) (f : V → Half K) : Prop where
  shot : Lens.Shot.Quality h r (fun v => (f v).shot)
  window : Hammock.Window.Quality h (fun v => (f v).win)

  trim (v) : Trim short (f v)
  light : UniformZ h (fun z : V × Coord K => (f z.1).light z.2)
  mark : UniformZ h (fun z : V × Coord K => (f z.1).mark short z.2)
  haze : UniformZ h (fun z : V × Coord K => (f z.1).haze short z.2)
  shine : UniformZ h (fun z : V × Launch K => (f z.1).shine z.2)
  canvas : UniformZ h (fun z : V × Coord K => (f z.1).canvas z.2)
  hinge : UniformZ h (fun z : V × Coord K => (f z.1).hinge z.2)
  knit : UniformZ h (fun z : V × Launch K => (f z.1).knit z.2)
  fine : UniformZ h (fun z : V × Launch K => (f z.1).fine z.2)

  mesh {v a} : Bright ((f v).light a) →
    Price (-r.stitch - h) ((f v).shot.mesh a.1)
  mesh_det {v a} : Bright ((f v).light a) →
    Low (h - 3*r.stitch) ((f v).shot.mesh a.1).det

  weights (v) : Weights h short (f v)

/-- Ready for testing. In addition to the wing criteria, includes
nominal metric width and agreement with the shots; and sail/mast
formulas at a representative (from making those sails). -/
structure Entry (c : Cell ρ) : Prop where
  escort (e) : Escort c.h c.gear c.short (c.half e)
  stave : Stave.Quality c.gear c.nom c.stave
  mast : Mast.Quality c.gear c.stave c.mast

  metric (e v) : (c.shot e v).g = c.nom v
  nom : UniformZ c.h (Function.uncurry c.nom)
  price (v x) : Price (-c.h) (c.nom v x)
  det (v x) : Low c.h (c.nom v x).det

  untiled : c.gear.tiled = false → ∀ e v, (c.half e v).mark c.short = 0
  freq {e v a} : Bright ((c.half e v).mark c.short a) →
    (c.stave v).sail.freq ((c.half e v).win.pos a) =
      (sign e / (c.shot e v).tau) • (c.shot e v).gradient a
  tile {e v a k} : Bright ((c.half e v).mark c.short a) → c.gear.Freq k →
    (c.mast v).tile k ((c.half e v).win.pos a) =
      KC.wave (k * (sign e * (c.shot e v).theta a.1))

/-! ## Pair criterion -/

/-- Per pen against an earlier wing. If resorting to weak clearance,
plan for riding with the earlier wing; use an approximation to the
tile phase in terms of those earlier wing labels. -/
structure Bond (X : Type) where
  weak : Bool
  roll : X → Launch K → K

def Bond.pull {X Y : Type} (B : Bond X) (p : Y → X) : Bond Y :=
  ⟨B.weak, fun y => B.roll (p y)⟩

def Bond.clear {X : Type} : Bond X := ⟨false, 0⟩

/-- Phase difference (actually used up to integers). -/
def slip (e : Bool) (f : Half K) (roll : Launch K → K) (a b : Coord K) : K :=
  sign e * f.shot.theta a.1 - roll b.1

/-- Strong transversality criterion against g. -/
structure Strong (fee : ℝ) (short : Bool) (f g : Half K) : Prop where
  ring {a b} : Bright (f.light a) → Bright (g.light b) → f.win.pos a = g.win.pos b →
    Low fee (f.shot.ring g.shot a b)
  chime {a b} : Bright (f.mark short a) → Bright (g.light b) → f.win.pos a = g.win.pos b →
    Low fee (f.shot.chime g.shot a b)

/-- Weak clearance criterion against g. The light test asks for
separation **and near alignment** (to use displaced rays). -/
structure Weak (fee pitch : ℝ) (f g : Half K) : Prop where
  sep {a b} : Bright (f.light a) → Bright (g.light b) → f.win.pos a = g.win.pos b →
    Low fee (f.shot.separation a)
  dir {a b} : Bright (f.light a) → Bright (g.light b) → f.win.pos a = g.win.pos b →
    Price (4*pitch) (f.shot.dir a - g.shot.dir b)

/-- Rolling criterion, in the weak case. -/
structure Rolled (cap : ℝ) (s t e : Bool) (f g : Half K) (roll : Launch K → K) : Prop where
  phase {a b} : Bright (f.mark s a) → Bright (g.haze t b) → f.win.pos a = g.win.pos b →
    ∃ k, IntK k ∧ High cap (slip e f roll a b - k)
  agree {a b b'} : Bright (f.mark s a) → Bright (g.haze t b) → f.win.pos a = g.win.pos b →
    Bright (g.haze t b') → g.win.pos b' = g.win.pos b →
    IntK (roll b.1 - roll b'.1)

/-- For levels in [0,1]: near 1 up to infinitesimals. -/
def NearOne (x : K) : Prop := ∀ t : ℝ, t < 1 → K.real t ≤ x

/-- Sail lifted to level 1 through one of the wings. -/
def HighMark (short : Bool) (f : Bool → Half K) (x : K4) : Prop :=
  ∃ e a, (f e).win.pos a = x ∧ NearOne ((f e).mark short a)

/-- Criterion to keep riding along g. -/
def Holds (short : Bool) (f : Bool → Half K) (g : Half K) : Prop :=
  ∀ ⦃b b' : Coord K⦄, b.1 = b'.1 → Bright (g.light b) → Bright (g.light b') →
    HighMark short f (g.win.pos b) → HighMark short f (g.win.pos b')

/-- Pairing criteria. Order: current pen `c`, earlier pen `d` (wing `i`). -/
structure Paired (c d : Cell ρ) (i : Bool) (B : Bond V) : Prop where
  widths : c.gear.b = d.gear.b
  strong : B.weak = false → ∀ e v, Strong (c.h + d.h) c.short (c.half e v) (d.half i v)
  weak : B.weak = true → ∀ e v, Weak (c.h + d.h) c.gear.pitch (c.half e v) (d.half i v)
  tiled : B.weak = true → c.gear.tiled = true
  roll : B.weak = true → UniformZ (c.h + d.h) (Function.uncurry B.roll)
  rolled : B.weak = true → ∀ e v,
    Rolled c.gear.cap c.short d.short e (c.half e v) (d.half i v) (B.roll v)
  holds : B.weak = true → ∀ v, Holds c.short (fun e => c.half e v) (d.half i v)

/-! ## Pose criteria -/

/-- Fixed valuation; if w is positive require stability with this margin. -/
def Certain (w : ℝ) (z : K → K) : Prop :=
  ∃ p, (∀ t ∈ delta, ExactPrice p (z t)) ∧
    (0 < w → ∀ t ∈ delta, High (p+w) (z t - z 0))

abbrev Label := K → Coord K

/-- Extra condition specifying how we lift the path, one per wing.
Used in single and pair tests, e.g. to ensure arc of phases. -/
abbrev Stamps := Bool → Label → Prop

/-- Through a pose. -/
structure Place (r : Gear) (s : Bool) (f : K → Half K) (x : K → K4)
    (ok : Label → Prop) (a : Label) : Prop where
  pos : ∀ t ∈ delta, (f t).win.pos (a t) = x t
  hazy : Hazy r f s a
  stamp : ok a

def Fixed {X : Type} (z : K → X) : Prop := ∀ t ∈ delta, z t = z 0

/-- Pose lifting criterion. The encounter checks use slightly
displaced paths; we therefore allow challenges y near x. The
`echo` switch allows limiting to constant position paths if hits
along the lease don't vary through the probe. -/
def Lease (echo : Bool) (r : Gear) (s : Bool) (f : K → Half K) (x : K → K4)
    (ok : Label → Prop) : Prop :=
  ∀ ⦃y : K → K4⦄, Arc y → (∀ t ∈ delta, High (1000*r.b) (y t - x t)) →
    (echo = true → Fixed y) →
    ∀ t ∈ delta, ∀ b, Bright ((f t).haze s b) → (f t).win.pos b = y t →
      ∃ a : Label, a t = b ∧ Place r s f y ok a ∧
        (echo = true → ∀ z, Fixed (fun u => (f u).wing.hit z (a u)))

def Lit (f : K → Half K) (a : Label) : Prop :=
  ∀ t ∈ delta, Bright ((f t).light (a t))

def Marked (s : Bool) (f : K → Half K) (a : Label) : Prop :=
  ∀ t ∈ delta, Bright ((f t).mark s (a t))

/-- Wing pose price tests. -/
structure Cut (w : ℝ) (s : Bool) (f : K → Half K) (a : Label) : Prop where
  norm : Marked s f a → Certain 0 (fun t => (f t).shot.norm (a t))
  time : Lit f a → Certain w (fun t => (f t).shot.time (a t))
  rate : 0 < w → Lit f a → Certain w (fun t => (f t).shot.rate (a t))
  tilt : 0 < w → Lit f a → ∀ t ∈ delta,
    High w ((f t).shot.tilt (a t) - (f 0).shot.tilt (a 0))
  gain : 0 < w → Lit f a → ∀ t ∈ delta,
    High w ((f t).shot.gain (a t) - (f 0).shot.gain (a 0))

/-- Single-pen conditions for one probe. The data in `c` are
snapshots through that probe. -/
structure Charged (w : ℝ) (echo : Bool) (c : Costume K) (x : K → K4) (σ : Stamps) : Prop where
  arc : Arc x
  fixed : echo = true → Fixed x
  nom : Tabs.Solid Tabs.arc (fun t => c.nom t (x t))
  lease (e) : Lease echo c.gear c.short (c.half e) x (σ e)
  cut (e) {a} : Place c.gear c.short (c.half e) x (σ e) a → Cut w c.short (c.half e) a

/-- Pair price tests and roll test. Use at a stamped pair. -/
structure Sync (w : ℝ) (B : Bond K) (s e : Bool) (f g : K → Half K)
    (a b : Label) : Prop where
  ring : B.weak = false → Lit f a → Lit g b →
    Certain w (fun t => (f t).shot.ring (g t).shot (a t) (b t))
  chime : B.weak = false → Marked s f a → Lit g b →
    Certain w (fun t => (f t).shot.chime (g t).shot (a t) (b t))
  sep : B.weak = true → Lit f a → Lit g b →
    Certain w (fun t => (f t).shot.separation (a t))
  phase : B.weak = true → Marked s f a →
    Arc (fun t => slip e (f t) (B.roll t) (a t) (b t))

/-- Pair condition through one probe. -/
def Synced (w : ℝ) (c d : Costume K) (i : Bool) (B : Bond K) (x : K → K4)
    (σ τ : Stamps) : Prop :=
  ∀ e ⦃a b⦄, Place c.gear c.short (c.half e) x (σ e) a →
    Place d.gear d.short (d.half i) x (τ i) b →
      Sync w B c.short e (c.half e) (d.half i) a b

/-! ## Coverage -/

/-- Coverage at all probes except a built-in isotropic class. -/
def Covers (P : Tabs.Weather ρ) (b : ℝ) (test : (K → V) → (K → K4) → Prop) : Prop :=
  ∀ q ∈ P \ Tabs.iso (1000*b), ∃ v x, test v x ∧ q = Tabs.ray (fun t => (v t, x t))

def Single (w : ℝ) (c : Costume K) (x : K → K4) : Prop :=
  ∃ echo σ, Charged w echo c x σ

def Double (w : ℝ) (c d : Costume K) (i : Bool) (B : Bond K) (x : K → K4) : Prop :=
  ∃ echo σ τ, Charged w echo c x σ ∧ Charged w echo d x τ ∧ Synced w c d i B x σ τ

def ray (c : Cell ρ) (e : Bool) (v : V) : Ruling :=
  Tabs.ruling ((c.stave v).wing e)

/-! ## Isotropic poses -/

def Moves {E : Type} [Prices E] [Sub E] (p : ℝ) (f : K → E) : Prop :=
  ∀ t ∈ delta, High p (f t - f 0)

/-- Isotropic arc. -/
def Soft {E : Type} [Prices E] [Sub E] [Arcs E] (p : ℝ) (f : K → E) : Prop :=
  Arc f ∧ Moves p f

/-- Cost test for using isotropic pose helpers. -/
structure Cheap (w p : ℝ) (c : Cell ρ) : Prop where
  lower : c.gear.cap + 100*w + 10^49*c.h ≤ p
  upper : p ≤ 1000*c.gear.b

def softStamp (h p : ℝ) : Stamps :=
  fun _ a => Soft (p - 10^44*h) a

/-- Some available movement estimates, useful e.g. when pairing
with pens which can't use the isotropic test. -/
structure Quiet (q : ℝ) (f : K → Half K) (a : Label) : Prop where
  head : Moves q (fun t => (f t).shot.head 0 (a t))
  dir : Lit f a → Moves q (fun t => (f t).shot.dir (a t))
  rate : Moves q (fun t => (f t).shot.rate (a t))
  gradient : Moves q (fun t => (f t).shot.gradient (a t))

/-! ## Echo criterion -/

namespace Echo

/-- At a lifting label path. -/
structure Returns (s : Bool) (f : K → Half K) (a : Label) : Prop where
  bright : Bright ((f 0).haze s (a 0))
  light : Fixed (fun t => (f t).light (a t))
  mark : Fixed (fun t => (f t).mark s (a t))
  haze : Fixed (fun t => (f t).haze s (a t))
  plus : Fixed (fun t => (f t).plus (a t))
  minus : Fixed (fun t => (f t).minus (a t))
  shine : Fixed (fun t => (f t).shine (a t).1)
  canvas : Fixed (fun t => (f t).canvas (a t))
  hinge : Fixed (fun t => (f t).hinge (a t))
  mesh : Lit f a → Fixed (fun t => (f t).shot.mesh (a t).1)
  fine : Lit f a → Fixed (fun t => difZ (f t).fine (a t).1)
  alike : ∀ t ∈ delta, Lens.Shot.Local 1 0 (f 0).shot (f t).shot (a 0) (a t)

/-- Echo test on one pen. -/
structure Repeats (c : Costume K) (σ : Stamps) : Prop where
  nom : Fixed c.nom
  lift (e) : ∀ t ∈ delta, ∀ b, Bright ((c.half e t).haze c.short b) →
    ∃ a, Returns c.short (c.half e) a ∧ σ e a ∧ a t = b

/-- Pair test on an echo. -/
def Cancels (c d : Costume K) (i : Bool) (B : Bond K) (σ τ : Stamps) : Prop :=
  B.weak = true → ∀ e ⦃a b⦄,
    Returns c.short (c.half e) a → σ e a → Returns d.short (d.half i) b → τ i b →
    Marked c.short (c.half e) a → (c.half e 0).win.pos (a 0) = (d.half i 0).win.pos (b 0) →
    Arc (fun t => slip e (c.half e t) (B.roll t) (a t) (b t))

end Echo

end Spark

end

namespace Spark
open ZoomCalc Silo

/-- Pose solver contract. -/
class Theory : Prop where
  /-- One pen. -/
  solo : ∀ [Zoom] {ρ : Type} [Finite ρ] {c : Cell ρ} {w} {P},
    Entry c → 0 ≤ w → w ≤ c.gear.b →
    Covers P c.gear.b (fun v x => Single w (c.pull v) x) →
    Tabs.Solo P c.gear w c.nom c.stave c.mast

  /-- Paired. -/
  cross : ∀ [Zoom] {ρ : Type} [Finite ρ] {c d : Cell ρ} {i B} {w} {P},
    Paired c d i B → Entry c → Entry d → 0 ≤ w → w ≤ c.gear.b →
    Covers P c.gear.b (fun v x => Double w (c.pull v) (d.pull v) i (B.pull v) x) →
    Tabs.Cross P c.gear w c.nom c.stave c.mast (fun v => (ray d i v).chart)
      (fun v => (ray d i v).velocity)

  charged : ∀ [Zoom] {ρ : Type} [Finite ρ] {c : Cell ρ} {w p v x},
    Entry c → 0 ≤ w → Cheap w p c → Soft p v → Soft p x →
    Charged w false (c.pull v) x (softStamp c.h p)

  synced : ∀ [Zoom] {ρ : Type} [Finite ρ] {c d : Cell ρ} {i B} {w p v x},
    Paired c d i B → Entry c → Entry d → 0 ≤ w →
    Cheap w p c → Cheap w p d → Soft p v → Soft p x →
    Synced w (c.pull v) (d.pull v) i (B.pull v) x (softStamp c.h p) (softStamp d.h p)

  quiet : ∀ [Zoom] {ρ : Type} [Finite ρ] {c : Cell ρ} {p v x} {e a},
    Entry c → 10^49*c.h ≤ p → Soft p v → Soft p x →
    Place c.gear c.short ((c.pull v).half e) x (softStamp c.h p e) a →
    Quiet (p - 10^46*c.h) ((c.pull v).half e) a

  single : ∀ [Zoom] {ρ : Type} [Finite ρ] {c : Cell ρ} {v σ},
    Entry c → Echo.Repeats (c.pull v) σ →
    ∀ w x, Single w (c.pull v) (fun _ => x)

  double : ∀ [Zoom] {ρ : Type} [Finite ρ] {c d : Cell ρ} {i B} {v σ τ},
    Paired c d i B → Entry c → Entry d →
    Echo.Repeats (c.pull v) σ → Echo.Repeats (d.pull v) τ →
    Echo.Cancels (c.pull v) (d.pull v) i (B.pull v) σ τ →
    ∀ w x, Double w (c.pull v) (d.pull v) i (B.pull v) (fun _ => x)

namespace Entry
export Theory (solo charged quiet single)
end Entry
namespace Paired
export Theory (cross synced double)
end Paired

end Spark

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
