module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastSnug
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.API

/-!
# Criteria on an individual pencil

Relay geometry (ADS rgeo). One stave from a layer, at a single
year, in a single frame. This is where our geodesic and aperture
constructions should end up.

* Start with the geometry (fits, on the region intended for
  painting). `bare` erases paint. In `Seat` we test readiness of
  geodesic data and calibration at a given ray location; this is
  considered on ink. Cf. `Geod.Token`.
* Paint and extrinsic fields set the necessitated region,
  and tags certify window coverage and coherence.
* Margins specify analytic security across snapshots.

We also give the criterion when needed for raw rendering.

See `Stagecast.Low` for the data itself and `Geod.Lens` for
the interface, in particular the shaft geometry for producing
`Shot.Center`. Width fees here are quoted in terms of the eventual
width (`Gear.b`). As elsewhere we pay for width in *exponents*
(possibly tiny). So a large fixed overhead factor in fees is
usually easy to budget.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL Stave Ultra ZoomCalc Lens
open scoped Matrix

variable [Zoom]

/-! ## Width fees, in order -/

/-- Fee before shooting geodesics. -/
def bid (r : Gear) : ℝ := r.b / 10^75

/-- Fee in the layer requirements, e.g. at the individual shot. -/
def ask (r : Gear) : ℝ := r.b / 10^58

/-- Fee after changing frames etc., as input to the lens and
crossing analysis. -/
def cleared (r : Gear) : ℝ := r.b / 10^51

namespace Half

/-! ## Geometry in one snapshot -/

/-- Ignore paint. E.g., two halves indistinguishable after this
operation can share many tests. The 1 for light is so calibration
tests can be given directly in terms of the shot vocabulary. -/
def bare {A : Type} [Zero A] [One A] (f : Half A) : Half A :=
  { f with
    win := { f.win with tag := 0 }
    ink := 0
    light := fun _ => 1
    shine := 0
    canvas := 0
    hinge := 0
    plus := 0
    minus := 0
    flag := 0
    mark := 0
    haze := 0 }

/-- First criteria; as with `Seat`, we'll apply this to the bare half. -/
structure BaseFit (r : Gear) (f : Half K) : Prop where
  hit : f.hit = f.fringe.hit f.guide
  origin : f.win.origin = 0
  window : f.win.tau = f.tau
  tau_pos : 0 < f.tau
  tau : ExactPrice r.pitch f.tau
  port : f.port = r.port
  port_pos : 0 < f.port
  port_small : f.port ≤ 1 / 10^6
  port_low : Low (min (ask r) (r.offset / 100)) f.port
  plain : r.tiled = false →
    f.fringe.tile = 0 ∧ f.fringe.tilt = 0 ∧ f.fringe.focus = 0 ∧ f.fringe.bias = 0
  bias (l) : Price (-bid r) (f.fringe.bias l)

/-- Tile gradient via the central shot's geodesic data. -/
def grad (f : Half K) (a : Coord K) : K4 :=
  ((f.guide.jac a)⁻¹)ᵀ *ᵥ (fun i => difZ f.fringe.tile a.1 (Wing.unit i).1)

/-- Square of this gradient. -/
def square (f : Half K) (a : Coord K) : K :=
  Geod.bil (f.guide.g (f.guide.Z a))⁻¹ (f.grad a) (f.grad a)

/-- Geometric tests at a point where we may be using the window
and/or making flights. Cf. `Geod.Token`. With the bare half, tilt
is being tested even irrespective of light at this point. -/
structure Seat (r : Gear) (f : Half K) (a : Coord K) : Prop where
  pos : f.win.pos =ᶠ[nhdsZ a] f.guide.Z
  guide : ∃ w, f.guide.Ready (bid r) w a
  fringe : f.fringe.Ready (bid r) f.guide a.1
  center : f.shot.Center (ask r) r a
  time : Low (ask r) (f.guide.heading a 0)
  square : r.tiled → 0 < f.square a ∧ Low (ask r) (f.square a)
  space : Price 0 (Fin.tail (f.guide.Z a))

/-- Mesh. -/
structure Grid (r : Gear) (f : Half K) (l : Launch K) : Prop where
  price : Price (-r.stitch - ask r) (f.shot.mesh l)
  det : Low (ask r - 3 * r.stitch) (f.shot.mesh l).det
  knit {d} : High r.b d →
    f.knit (l+d) = f.knit l + (f.shot.mesh l) *ᵥ d

/-- Duplicate launch. -/
structure Dub (r : Gear) (f : Half K) (l k : Launch K) : Prop where
  launch : ∃ p, ∀ l' ∈ disc p l,
    f.guide.q (l' + (k-l)) = f.guide.q l' ∧
    f.guide.lead (l' + (k-l)) = f.guide.lead l' ∧
    f.guide.j (l' + (k-l)) = f.guide.j l'
  fringe : f.fringe.Match f.fringe l (k-l)
  q : f.q l = f.q k
  p : f.p l = f.p k
  theta : IntK (f.shot.theta l - f.shot.theta k)
  knit (i) : IntK (f.knit l i - f.knit k i)
  mask : IntK ((r.ratio * f.fringe.base l + f.fine l) - (r.ratio * f.fringe.base k + f.fine k))
  knit_shift {d} : High r.b d → f.knit (l+d) - f.knit l = f.knit (k+d) - f.knit k
  fine_shift {d} : High r.b d → f.fine (l+d) - f.fine l = f.fine (k+d) - f.fine k

/-! ## Painting -/

/-- Visibility. Haze is tested with a short parameter, flag
doesn't depend on this. The unions of the two regions should be
covered by tags. -/
def Visible (f : Half K) (a : Coord K) : Prop :=
  (∃ i, 0 < f.haze i a) ∨ 0 < f.flag a

/-- Locus where we test consistency. -/
def Check (f : Half K) (a : Coord K) : Prop :=
  f.Visible a ∨ f.win.Tagged a

/-- Bringing along the paint when going to another lift. -/
structure Echo (f : Half K) (a b : Coord K) : Prop where
  snd : a.2 = b.2
  light (s) : f.light (a.1,s) = f.light (b.1,s)
  flag : f.flag a = f.flag b
  haze (i) : f.haze i a = f.haze i b
  mark (i) : f.mark i a = f.mark i b
  ink (s) : f.ink (a.1,s) = f.ink (b.1,s)
  shine : f.shine a.1 = f.shine b.1
  canvas : f.canvas a = f.canvas b
  hinge : f.hinge a = f.hinge b
  plus (s) : f.plus (a.1,s) = f.plus (b.1,s)
  minus (s) : f.minus (a.1,s) = f.minus (b.1,s)

/-- Criteria at a snapshot. -/
structure Groom (r : Gear) (f : Half K) : Prop where
  fit : f.bare.BaseFit r
  seat {a} : Bright (f.ink a) → f.bare.Seat r a
  grid {a} : Bright (f.light a) → f.bare.Grid r a.1
  aperture : f.shot.Aperture (ask r)
  between (l) {s t v : K} : s ≤ t → t ≤ v →
    min (f.light (l,s)) (f.light (l,v)) ≤ f.light (l,t)

  light (a) : f.light a ∈ Set.Icc 0 1
  flag (a) : f.flag a ∈ Set.Icc 0 1
  haze (i a) : f.haze i a ∈ Set.Icc 0 1
  mark (i a) : f.mark i a ∈ Set.Icc 0 1
  tag (j a) : f.win.tag j a ∈ Set.Icc 0 1

  haze_light (i) {a} : 0 < f.light a → f.haze i a = 1
  haze_mark {i a} : 0 < f.mark i a → f.haze i a = 1
  flag_mark {i a} : 0 < f.mark i a → f.flag a = 1
  mark_light : r.tiled → ∀ i, ∀ {a}, 0 < f.light a → f.mark i a = 1
  plain : r.tiled = false → f.flag = 0 ∧ f.mark = 0

  check {a} : f.Check a → f.ink a = 1
  echo {a b} : f.Check a → f.Check b → f.win.pos a = f.win.pos b → f.Echo a b
  dub {a b} : 0 < f.light a → 0 < f.light b → f.win.pos a = f.win.pos b →
    f.bare.Dub r a.1 b.1

  cover {a} : f.Visible a →
    ∃ b j, f.win.pos a = f.win.pos b ∧ 9/10 ≤ f.win.tag j b
  unique (j) {a b} : 1/10 < f.win.tag j a → 1/10 < f.win.tag j b →
    f.win.pos a = f.win.pos b → a = b
  growth {a} : f.win.Tagged a → Cart.size a ≤ (1 + |f.win.pos a 0| + f.tau⁻¹)^2

/-- Inter-wing comparisons for a single stave. -/
structure Duo (r : Gear) (f : Bool → Half K) : Prop where
  disjoint {a b} : r.tiled = false → (f false).win.pos a = (f true).win.pos b →
    Bright ((f false).light a) → ¬ Bright ((f true).light b)
  agree {i j a b} :
    (f i).win.pos a = (f j).win.pos b →
    0 < (f i).flag a → (0 < (f j).flag b ∨ (f j).win.Tagged b) →
    IntK (Wing.sign i * (f i).shot.theta a.1 - Wing.sign j * (f j).shot.theta b.1)

/-! ## Margins -/

/-- First criteria, globally. We are varying the spectator parameter,
here one-dimensional. The family's metric will be assumed wide
already, so we don't cover that here. -/
structure Platform (r : Gear) (f : K → Half K) : Prop where
  tau (v w) : (f v).tau = (f w).tau
  guide_q : Lifts (fun z : K × Launch K => (f z.1).guide.q z.2)
  guide_lead : Lifts (fun z : K × Launch K => (f z.1).guide.lead z.2)
  guide_j : Lifts (fun z : K × Launch K => (f z.1).guide.j z.2)
  tile : UniformZ (bid r) (fun z : K × Launch K => (f z.1).fringe.tile z.2)
  base : UniformZ (bid r) (fun z : K × Launch K => (f z.1).fringe.base z.2)
  tilt : UniformZ (bid r) (fun z : K × Launch K => (f z.1).fringe.tilt z.2)
  focus : UniformZ (bid r) (fun z : K × Launch K => (f z.1).fringe.focus z.2)
  bias : UniformZ (bid r) (fun z : K × Launch K => (f z.1).fringe.bias z.2)
  pos : UniformZ (ask r) (fun z : K × Coord K => (f z.1).win.pos z.2)
  q : UniformZ (ask r) (fun z : K × Launch K => (f z.1).q z.2)
  p : UniformZ (ask r) (fun z : K × Launch K => (f z.1).p z.2)
  knit : UniformZ (ask r) (fun z : K × Launch K => (f z.1).knit z.2)
  fine : UniformZ (ask r) (fun z : K × Launch K => (f z.1).fine z.2)

/-- Joint through a seat. -/
structure AtSeat (r : Gear) (f : K → Half K) (v : K) (a : Coord K) : Prop where
  launch : FairZ (bid r) (v, a.1)
    (fun z => (f z.1).guide.probe ((f v).guide.q a.1) z.2)
  fringe : Geod.Fringe.Joint (bid r) (fun t => (f t).fringe) v a.1

/-- Further through the labels of bright lamps. -/
structure Thread (r : Gear) (f : K → Half K) (v : K) (l : Launch K) : Prop where
  knit {d} : Price 0 d →
    Price (-r.stitch - ask r) (difZ (fun z : K × Launch K => (f z.1).knit z.2) (v,l) d)
  fine {d} : Price 0 d →
    Price (-ask r) (difZ (fun z : K × Launch K => (f z.1).fine z.2) (v,l) d)

/-- A sufficient condition for especially good chart conditioning,
sometimes needed (see `Toll.Token`). -/
structure Sharp (r : Gear) (f : K → Half K) (v : K) (a : Coord K) : Prop where
  rate {d} : Price 0 d →
    Price (-r.η / 100) (difZ (fun z : K × Coord K => (f z.1).guide.Z z.2) (v,a) d)
  jac : Low (r.η / 100) ((f v).guide.jac a).det

/-- Criterion for families. -/
structure Broad (r : Gear) (f : K → Half K) : Prop where
  groom (v) : (f v).Groom r
  platform : Platform r (fun v => (f v).bare)
  atSeat {v a} : Bright ((f v).ink a) → AtSeat r (fun t => (f t).bare) v a
  thread {v a} : Bright ((f v).light a) → Thread r (fun t => (f t).bare) v a.1
  tag (i) : UniformZ (ask r) (fun z : K × Coord K => (f z.1).win.tag i z.2)
  ink : UniformZ (ask r) (fun z : K × Coord K => (f z.1).ink z.2)
  light : UniformZ (ask r) (fun z : K × Coord K => (f z.1).light z.2)
  flag : UniformZ (ask r) (fun z : K × Coord K => (f z.1).flag z.2)
  mark (i) : UniformZ (ask r) (fun z : K × Coord K => (f z.1).mark i z.2)
  haze (i) : UniformZ (ask r) (fun z : K × Coord K => (f z.1).haze i z.2)
  canvas : UniformZ (ask r) (fun z : K × Coord K => (f z.1).canvas z.2)
  hinge : UniformZ (ask r) (fun z : K × Coord K => (f z.1).hinge z.2)
  plus : UniformZ (ask r) (fun z : K × Coord K => (f z.1).plus z.2)
  minus : UniformZ (ask r) (fun z : K × Coord K => (f z.1).minus z.2)
  shine : UniformZ (ask r) (fun z : K × Launch K => (f z.1).shine z.2)

def SharpThrough (r : Gear) (f : K → Half K) : Prop :=
  ∀ ⦃v a⦄, 0 < (f v).light a → Sharp r (fun t => (f t).bare) v a

/-! ## Criteria for raw rendering -/

/-- For bare halves. -/
structure BareRender (f : Half K) (g : Hy (Half ℝ)) : Prop where
  hit : Ev (g.hit = Geod.Raw.hit g.tau g.fringe g.guide)
  tau : Reads f.tau g.tau
  port : Reads f.port g.port
  window : Reads f.win.tau g.win.tau
  origin : Reads f.win.origin g.win.origin
  metric : Models f.guide.g g.guide.g
  guide_q : Models f.guide.q g.guide.q
  guide_lead : Models f.guide.lead g.guide.lead
  guide_j : Models f.guide.j g.guide.j
  tile : Models f.fringe.tile g.fringe.tile
  base : Models f.fringe.base g.fringe.base
  tilt : Models f.fringe.tilt g.fringe.tilt
  focus : Models f.fringe.focus g.fringe.focus
  bias : Models f.fringe.bias g.fringe.bias
  pos : Models f.win.pos g.win.pos
  q : Models f.q g.q
  p : Models f.p g.p
  knit : Models f.knit g.knit
  fine : Models f.fine g.fine

/-- Compatibility with raw input where needed. -/
structure Render (f : Half K) (g : Hy (Half ℝ)) : Prop where
  bare : f.bare.BareRender g.bare
  tag (i) : Models (f.win.tag i) (g.win.tag i)
  ink : Models f.ink g.ink
  light : Models f.light g.light
  flag : Models f.flag g.flag
  canvas : Models f.canvas g.canvas
  hinge : Models f.hinge g.hinge
  plus : Models f.plus g.plus
  minus : Models f.minus g.minus
  shine : Models f.shine g.shine

end Half

/-! ## Complete criterion -/

/-- The regions where we test the band. -/
def Half.Glit (f : Half K) (a : Coord K) : Prop :=
  Bright (f.light a) ∨ Bright (f.flag a)

/-- All together, with also the screening band criterion (for the
momentum probes). In applying this we'll want validity of the gear;
here the halves are already supplying port bounds. We'll also want
the shared metric of sufficient quality. -/
structure Costume.Fit (c : Costume K) (band : K → K4 → K) : Prop where
  fee : c.h = cleared c.gear
  broad (e) : Half.Broad c.gear (c.half e)
  duo (v) : Half.Duo c.gear (fun e => c.half e v)
  metric (e v) : (c.half e v).guide.g = c.nom v
  lifts : Lifts (Function.uncurry band)
  band {v e a} : (c.half e v).Glit a →
    let x := (c.half e v).win.pos a
    let b := ask c.gear
    0 < band v x ∧ Price (-b) (band v x) ∧ Low b (band v x) ∧
    Hol (Function.uncurry band) (disc b (v,x))

def Costume.Sharp (c : Costume K) : Prop :=
  ∀ e, Half.SharpThrough c.gear (c.half e)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
