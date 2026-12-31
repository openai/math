module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderEvolution.Time
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Itin.PhaseAtlasesOnEachLane
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MemoryStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Volume
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FieldAndPacketColumns
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Surface
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Relations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Pages
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Spool
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Basic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Note
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Late
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Protocol for the long flight

Paper II A14.5: a retarded update around the loop. Algebraic states in
the solver include a compact spool of layer variables and vacuum jumps. In
this interface we expose the vacuum jumps and the resulting full solution,
with quantitative memory bounds. In particular we track the tiny
off-stripe mass needed for the short-stage initialization.

We solve given a launch (including free mass and a tension coefficient
on the entire flight, and the old solution on a launch interval).
`Launch.Good` specifies what we need of it. The solution `Song` will match
it exactly on the quiet overlap (slightly shorter than that interval).
Additionally the solver takes an incident vacuum; for the local layer
equations we only need to know the total vacuum field.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.CylinderEvolution
open Analysis.AsymptoticField Set Memory FiberEquations
open scoped FastPack

variable [Scale] [Params] [FarApart]

/-!
## Fields and symbol budgets for the long flight

Horizontal coordinates `(t,x)`: terminal time and normalized arclength in
the laboratory frame. `Base` denotes packets in those variables, `Sky` adds
a transverse height for vacuum fields, `Fleet` ranges over layer labels as well.

For estimates we use the plain box on the surface (both costs `‖B‖ / ‖t‖`);
for vacuum fields, the same with height directions up to the collar reach.
Inside the layer use the phase memory key.
-/

section

@[reducible] instance cellCap : CellCap win.slab where
  radius := ‖ns (-2)‖
  radius_pos := norm_pos_iff.mpr (cpowN_pos _).ne'
  radius_le := by
    change ‖ns (-2)‖ ≤ Real.exp (-1e26)
    rw [norm_cpowN, Real.exp_le_exp]
    norm_num [Ex.N]

abbrev Base := Packet win.slab
abbrev Sky := Packet win.slab.sky
abbrev Fleet := win.slab.Vol

abbrev wall [EmissionCurve] := EmissionCurve.wall win.slab

abbrev column := Column.pkt win.slab Frame.et Frame.ez

abbrev whole := win.slab.dom

def before (s : 𝓡) := {x : TZ | x ∈ whole ∧ x.1 < s}

abbrev overlapPatch := before overlap
abbrev launchPatch := before covered

/-- A test site for estimates on the film. -/
structure Site where
  b : Block
  i : Strip
  pos : TZ
  y : 𝓡
  q : 𝓡

abbrev Site.coord (s : Site) : TZYQ := ((s.pos, s.y), s.q)

def Site.Valid (s : Site) (region : Set TZ := whole) : Prop :=
  s.pos ∈ region ∧ s.coord ∈ win.slab.qSlab.dom

/-- Prototype meridional speeds, one packet per block and strip. -/
def cruise [Layout] [LayoutBounds] : Fleet :=
  fun b i => (Itin.lab b i).proto

variable [EmissionCurve] [EmissionCurve.Props]

def chart : Chart where
  per := EmissionCurve.per
  B := ‖B‖
  y := yBand.radius
  base := ‖emissionTimescale‖
  mode := none
  per_big := .inr ⟨EmissionCurve.per_pos, by rw [EmissionCurve.norm_per]; trop []⟩
  one_lt_B := by trop []
  B_le := by trop []
  cap_y := le_rfl
  y_le := yBand.radius_lt.le
  base_big := le_rfl
  base_eq _ := rfl

def skyDir (x : TZ) := chart.dir x ×ˢ Column.heightTile.cap

/-- Plain rate estimate, with rates varying with time on this leg.
Includes reality and rail-periodicity. -/
structure ZoneBudget {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {d : Tile X}
    (base : X → TZ) (dir : TZ → Set X) (f : Packet d) (a : TZ → ℝ) : Prop where
  real : star f = f
  periodic : f.ZPeriodic EmissionCurve.per
  pays {x} : x ∈ d.dom → Packet.Pays (.box (dir (base x)) x) f (a (base x))

abbrev Plain (f : Base) := ZoneBudget (fun x => x) chart.dir f
abbrev High (f : Sky) := ZoneBudget Prod.fst skyDir f

structure Aloft (air : Air Sky) (a v : TZ → ℝ) : Prop where
  φ : High air.φ a
  r : High air.v.r v
  z : High air.v.z v
  ang : High air.v.a v

/-- Power in time, the argument is the (positive for decay) exponent. -/
abbrev decay (p : ℝ) (x : TZ) := ‖x.1‖ ^ (-p)

abbrev rad (x : TZ) := ‖EmissionCurve.r x.2‖

/-- Improvement factor for angular derivatives. -/
abbrev focus (x : TZ) := max (rad x)⁻¹ ‖x.1‖⁻¹

variable [Layout] [LayoutBounds]

abbrev Site.atlas (s : Site) := Itin.lab s.b s.i

/-- Rate estimate on layers, with memory along free cruise. Includes
reality and rail-periodicity (globally even when estimates only on a patch). -/
structure Aboard (region : Set TZ) (f : Fleet) (a : Site → ℝ) : Prop where
  real : star f = f
  periodic b i : (f b i).ZPeriodic EmissionCurve.per
  pays {s : Site} : s.Valid region →
    Packet.Pays (chart.key s.atlas s.coord) (f s.b s.i) (a s)

/-- Near a localized mass stripe, including repeats around the loop. -/
def Localized (s : Site) : Prop :=
  s.q ∈ s.atlas.stripe ∧ ‖chart.bar (s.atlas.A s.coord)‖ ≤ ‖L0‖ ^ 2

open Classical in
/-- Near vs off-stripe budget, in the *density* normalization. -/
def patches (near far : TZ → ℝ) (s : Site) : ℝ :=
  if Localized s then near s.pos else far s.pos

end

/-!
## Rate boxes in flight

Time length dominates even the wake cutoff: both horizontal widths
are equal to `stretch t`.
-/

section

abbrev stretch (t : 𝓡) := ‖t‖ / ‖B‖
def ball (t : 𝓡) := {x : 𝓡 | ‖x‖ ≤ stretch t}

variable {t : 𝓡} {x : TZ}

theorem lower (ht : t ∈ win.tile.dom) : ‖Dawn‖ ≤ ‖t‖ := (win_bounds ht).2.1
theorem upper (ht : t ∈ win.tile.dom) : ‖t‖ ≤ ‖duration‖ := (win_bounds ht).2.2

private theorem win_before (ht : t ∈ win.tile.dom) {s} (hs : ‖s‖ ≤ ‖emissionTimescale‖) : t < s := by
  apply neg_lt_neg_iff.mp
  refine col_lt (neg_nonneg.mpr (win_bounds ht).1.le) ?_
  rw [norm_neg, norm_neg]
  exact hs.trans_lt (norm_emissionTimescale_lt_Dawn.trans_le (lower ht))

theorem win_early (ht : t ∈ win.tile.dom) : Early t :=
  early_start.mono (win_before ht Time.norm_start.le).le

theorem late_stretch (ht : t ∈ win.tile.dom) : (Slot.late t)⁻¹ = stretch t := by
  rw [Slot.late_early (win_early ht), inv_div]

theorem lower_x (hx : x ∈ whole) : ‖Dawn‖ ≤ ‖x.1‖ := lower hx.1
theorem upper_x (hx : x ∈ whole) : ‖x.1‖ ≤ ‖duration‖ := upper hx.1

theorem stretch_gt (ht : t ∈ win.tile.dom) : 1 < stretch t := by
  trop [lower ht]

theorem stretch_lt (ht : t ∈ win.tile.dom) : stretch t < EmissionCurve.span := by
  trop [upper ht]

variable [EmissionCurve] [EmissionCurve.Props]

theorem chart_S (ht : t ∈ win.tile.dom) : chart.S t = ‖t‖ :=
  max_eq_left (norm_emissionTimescale_lt_Dawn.le.trans (lower ht))

theorem chart_Z (hx : x ∈ whole) : chart.Z x = ‖x.1‖ := by
  rw [Chart.Z, chart_S hx.1]
  have : ‖P‖ ≤ ‖x.1‖ := by trop [lower_x hx]
  exact max_eq_left (min_le_of_left_le this)

theorem chart_τ (ht : t ∈ win.tile.dom) : chart.τ t = (stretch t)⁻¹ := by
  rw [Chart.τ, chart_S ht, stretch, inv_div]
  rfl

theorem chart_ζ (hx : x ∈ whole) : chart.ζ x = (stretch x.1)⁻¹ := by
  rw [Chart.ζ, chart_Z hx, stretch, inv_div]
  rfl

theorem chart_dir (hx : x ∈ whole) :
    chart.dir x = ball x.1 ×ˢ ball x.1 := by
  rw [Chart.dir, chart_τ hx.1, chart_ζ hx, inv_inv]
  rfl

theorem mem_dir (hx : x ∈ whole) {v} :
    v ∈ chart.dir x ↔ ‖v‖ ≤ stretch x.1 := by
  rw [chart_dir hx, Prod.norm_def, max_le_iff]
  rfl

theorem chart_good (ht : t ∈ win.tile.dom) : chart.Good t := by
  have neg := (win_bounds ht).1
  refine ⟨fun h => (neg.not_gt h).elim, fun _ => ?_⟩
  refine (win_before ht ?_).le
  rw [norm_neg, norm_mul, norm_ofNat_col, one_mul]

end

/-! ## Data of the solver -/

-- Align the instance path in `page`.
namespace FastFlight
@[reducible] scoped instance (priority := high) : NormedCommRing Base := inferInstance
@[reducible] scoped instance (priority := high) :
    @NormedAlgebra 𝓒 Base _ (@SeminormedCommRing.toSeminormedRing _
      NormedCommRing.toSeminormedCommRing) :=
  inferInstance

@[reducible] scoped instance (priority := high) : NormedCommRing Fleet := inferInstance
@[reducible] scoped instance (priority := high) :
    @NormedAlgebra 𝓒 Fleet _ (@SeminormedCommRing.toSeminormedRing _
      NormedCommRing.toSeminormedCommRing) :=
  FiberEquations.cacheVol

end FastFlight
open scoped FastFlight
abbrev page : Page TZ Base Fleet (Pack Label 𝓒) := FiberEquations.pkt win.slab Frame.et Frame.ez

abbrev Weather := Side → Air Sky
abbrev Tale := Story Base Fleet

/-- Input data besides incident: string coefficient, free density,
old layer solution, old pair of vacuum columns. -/
abbrev Launch := (Fleet × Fleet) × Tale × Weather

namespace Launch

variable (l : Launch)

abbrev weight := l.1.1
abbrev free := l.1.2
abbrev story := l.2.1
abbrev air := l.2.2

abbrev mk (weight free : Fleet) (story : Tale) (air : Weather) : Launch :=
  ((weight, free), story, air)

end Launch

/-- Jump diagnostic: change of potential jump, two components of
change of flux jump. -/
abbrev Change := Base × Base × Base

abbrev Edge := Base × Base

namespace Change
variable (c : Change)

abbrev j := c.1
abbrev d₀ := c.2.1
abbrev d₁ := c.2.2

variable [EmissionCurve]

abbrev current := wall.R * c.d₁

def flux := c.d₀ + Packet.dz c.current

def edge : Edge := (c.j, c.flux)

abbrev M := decay 1.88

/-- The three fields stay within the potential-jump budget. -/
abbrev Sheet [EmissionCurve.Props] :=
  Plain c.j M ∧ Plain c.d₀ M ∧ Plain c.d₁ M

end Change

abbrev Song := Tale × Weather × Change

namespace Song
variable (s : Song)

abbrev story := s.1
abbrev air := s.2.1
abbrev change := s.2.2

abbrev mk (story : Tale) (air : Weather) (change : Change) : Song :=
  (story, air, change)

end Song

namespace FastFlight

fast_pair 𝓡 Launch

fast_pair 𝓡 Song

end FastFlight

section
variable [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds]

def reel : Reel Base Fleet where
  wall := CylinderEvolution.wall
  ri := EmissionCurve.riPkt win.slab
  gi := EmissionCurve.giPkt win.slab
  invsq := ((EmissionCurve.c ^ 2)⁻¹ : 𝓡)
  free := cruise

/-- A solution on a patch: exact layer laws on a chosen branch,
vacuum and matching traces. As usual, data also defined outside patch,
with some global requirements (e.g., small rim heights here). -/
structure Exact (region : Set TZ) (weight : Fleet) (story : Tale) (air : Weather) : Prop where
  laws : page.Laws region wall weight story
  branch : reel.Branch page region story
  dry : story.film.w = 0
  dryThread : story.thread.wq = 0
  reach (b : Side) : ‖(story.rim b).h‖ < Column.reach
  vacuum (b : Side) : column.Vacuum region wall (air b)
  traces (b : Side) : column.Traces page region wall (story.rim b) (air b)

structure Background (weight free : Fleet) : Prop where
  tension : Aboard whole weight (fun _ => scalePowerNorm (-100))
  budget : Aboard whole free (patches (fun _ => Real.exp 1e50) (fun _ => 0))
  transport : page.dtL free + cruise * page.dxL free = 0

/-- Data requirement for launching: quantitative matching to free flow
through `launchPatch`, axisymmetric inherited vacuum and inner displacement. -/
structure Launch.Good (l : Launch) : Prop where
  basis : Background l.weight l.free
  exactOld : Exact launchPatch l.weight l.story l.air
  u : Aboard launchPatch (l.story.film.u - cruise) (fun _ => scalePowerNorm (-1.75))
  v : l.story.film.v = 0
  m : Aboard launchPatch (l.story.film.m - l.free)
    (patches (fun _ => scalePowerNorm (-0.65)) (fun _ => scalePowerNorm (-1100)))
  wx : l.story.thread.wx = 0
  wa : l.story.thread.wa = 1
  inner : Plain l.story.inner.h (fun _ => scalePowerNorm (-0.85))
  inner_da : Packet.da l.story.inner.h = 0
  air (b : Side) : Aloft (l.air b) (fun _ => scalePowerNorm (-0.90)) (fun _ => scalePowerNorm (-1.93))
  air_da (b : Side) : (l.air b).via Packet.da = 0

/-- Data requirement for the regular return port. -/
structure Incoming (a : Air Sky) : Prop where
  vacuum : column.Vacuum whole wall a
  old : column.AirEq overlapPatch a 0
  size : Aloft a (fun _ => scalePowerNorm (-2.05)) (fun _ => scalePowerNorm (-3.05))

abbrev potential (x : TZ) := max (decay 1.88 x) (scalePowerNorm (-0.90))

abbrev pressure (x : TZ) := max (decay 2.87 x) (scalePowerNorm (-0.90))

abbrev strayMass := patches (decay 0.60) (fun _ => scalePowerNorm (-1000))

/-- Sizes of vacuum columns, with a premium on angular derivatives. -/
structure AirBounds (air : Weather) : Prop where
  size (b : Side) : Aloft (air b) potential (decay 1.87)
  angular (b : Side) : Aloft ((air b).via Packet.da) (decay 1.88)
    (fun x => focus x * decay 1.87 x)

/-- Long-flight budgets; compare `A14:budgets`. Keep even absolute pressure
(pay also for a possibly large inherited potential). -/
structure FilmBounds (free : Fleet) (s : Tale) : Prop where
  u : Aboard whole (s.film.u - cruise) (fun p => decay 1.67 p.pos)
  v : Aboard whole s.film.v (fun p => decay 1.67 p.pos / rad p.pos ^ 2)
  m : Aboard whole (s.film.m - free) strayMass
  h : Aboard whole s.film.h (fun p => decay 0.80 p.pos)
  h_da : Aboard whole (page.daL s.film.h) (fun p => focus p.pos * decay 0.80 p.pos)
  press : Aboard whole s.film.p (fun p => pressure p.pos)
  wx : Aboard whole s.thread.wx (fun p => decay 0.60 p.pos)
  wa : Aboard whole (s.thread.wa - 1) (fun p => decay 0.60 p.pos)
  k : Aboard whole (page.lift wall.R * s.thread.k - 1) (fun p => decay 0.59 p.pos)
  height (b : Side) : Plain (s.rim b).h (decay 0.80)
  height_da (b : Side) : Plain (Packet.da (s.rim b).h) (fun x => focus x * decay 0.80 x)
  rimPress (b : Side) : Plain (s.rim b).p pressure

/-- Long-flight solution, with budgets for recording dynamic jumps.
See also `Song.Mix` (in `Pilot`) for the actual decomposition of the vacuum. -/
structure Song.Good (l : Launch) (s : Song) : Prop where
  solution : Exact whole l.weight s.story s.air
  air : AirBounds s.air
  film : FilmBounds l.free s.story
  change : s.change.Sheet
  oldJump : page.Base overlapPatch s.change.j 0
  oldFlux : page.Base overlapPatch s.change.flux 0
  oldAir (b : Side) : column.AirEq overlapPatch (s.air b) (l.air b)
  oldStory : page.StoryEq overlapPatch s.story l.story

omit [EmissionCurve] [EmissionCurve.Props] in
theorem along_cruise (f : Fleet) (b i) :
    (page.dtL f + cruise * page.dxL f) b i = (Itin.lab b i).free (f b i) := by
  rw [Pi.add_apply, Pi.add_apply, Pi.mul_apply, Pi.mul_apply,
      page, pkt_dtL, pkt_dxL, cruise, Atlas.free_eq]
  rfl

end

/-!
## Long flight in the global construction

We index the old and new solution records by notes of the two-way
solver, i.e. including grating trials.
-/

open ThroughLayer

variable [Capacity]

class Route where
  launch : Note → Launch
  orbit : Note → Song

export Route (launch orbit)

variable [Route] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds]

class Route.Law : Prop where
  launch_good : ∀ n ∈ noteSet, (launch n).Good
  orbit_good : ∀ n ∈ noteSet, (orbit n).Good (launch n)
  rig_launch : RigOn launch noteSet
  rig_orbit : RigOn orbit noteSet

export Route.Law (launch_good orbit_good rig_launch rig_orbit)

end HarmonicTransfer.CylinderEvolution

end

end OAI.MathematicalPhysics.NavierStokes
