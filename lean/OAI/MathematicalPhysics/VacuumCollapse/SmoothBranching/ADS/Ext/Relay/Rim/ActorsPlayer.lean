module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.ActorsPastel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Environment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Torque
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Weft.Pattern.Paid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.OrthPrice

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# A player at the rim

A player: one side of one cap stencil.

* From `Environment` data: support/profile, aperture,
  and seat conditions (via the torque criterion).
* Given tags, knitting, prices, copying and duplicate conditions:
  snapshot and joint criteria `Half.Broad`.
* Echoes from chart shifts.
* Change of crop above flood.
* A year kit (`Gala`) collecting geometry and price inputs,
  sufficient for single-cell validation `Role.Score` on the rim layer.

Cf. ADS rgeo, especially “Short reflected arcs and the cap”; also bchirp.
The basic setting (`Player`) is an individual side, at an individual
crop, so most estimates don't have to know the rest of the stave.
`Player.Plays`, `Funded` and `Returns` separate three kinds of inputs:
the geometry with its intrinsic width; further data at a particular
working price schedule; the duplicate tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KSolve

section
open Ultra ZoomCalc DSL Geod
open scoped Matrix

variable [Zoom]

theorem bright_pos {a} (ha : Stave.Bright a) : 0 < a :=
  let ⟨_, hc, h⟩ := ha
  lt_of_lt_of_le (by simpa using K.real_strictMono hc) h

private theorem uniform_const {A B R S : Type} [Sub A] [Prices A] [Arcs A] [Arcs B]
    [Reps A R] [Reps B S] {w : ℝ} (b : B) :
    UniformZ w (fun _ : A => b) :=
  ⟨.const _, fun _ => .const _⟩

variable [Request] [Design] [Forecast] [Block]
open Stave ZoomCalc.Cart Silo

/-- One painted congruence; prices and tests are to be layered on this.
The variable in K indexing the nominee may be varied jointly with shot parameters. -/
structure Player where
  p : Ground
  b : Brochure
  i : Seat
  k : Crop

namespace Player
variable (d : Player)

abbrev park := d.p.park

def ride := d.p.ride d.b d.i
def half := d.p.half d.b d.i d.k
def piece := d.p.piece d.b d.i d.k

/-- Pane data independent of spectator. -/
def board : Easel where
  m := d.park.m
  i := d.i
  t := (d.ride 0).t
  tau := (d.piece 0).tau
  h := (d.piece 0).h
  gap := (d.piece 0).gap
  tide := (d.piece 0).tide

def fit := (d.piece 0).fit

def site (v : K) (a : Coord K) : Site K :=
  ⟨d.i.gate, d.i.south, (d.ride v).f.pos a⟩

/-- Through an open rectangle containing the ink. The fit is the identity there. -/
abbrev Open (a : Coord K) := d.park.Strip 86 8.6 a

/-- Qualitative input. -/
structure SetUp (r : ℝ) : Prop where
  safe (v) : (d.ride v).Safe r
  coast : d.park.Coastline
  tide : 0 < d.board.tide
  small : d.board.tide ≤ d.park.ε 630
  pastel (v) : (d.piece v).Pastel

open scoped Short
section
variable {d} {r : ℝ} {v : K} {a : Coord K}

theorem Open.pad (ha : d.Open a) : d.park.Pad a := ha.mono (by ksolve []) (by ksolve [])
theorem Open.box (ha : d.Open a) : d.park.Box a := ha.pad.box

theorem pos (d : Player) (ha : d.Open a) (v) : (d.half v).win.pos a = (d.ride v).f.Z a :=
  (d.ride v).pos_pad d.board.tau ha.pad

theorem ink (d : Player) (ha : (d.half v).ink a ≠ 0) : d.Open a :=
  (Ride.rect_support (r := d.ride v) (τ := d.board.tau)
    (m := 83) (n := 85) (u := 8.3) (v := 8.5) (by ksolve []) (by ksolve []) ha).mono
    (by ksolve []) (by ksolve [])

theorem fit_box (d : Player) (a) : d.park.Box (d.fit a) :=
  (d.ride 0).fit_box d.board.tau a

theorem fit_eq (d : Player) (ha : d.park.Pad a) : d.fit a = a :=
  (d.ride 0).fit_eq d.board.tau ha

namespace SetUp
variable (h : d.SetUp r)
include h

theorem sea (ha : d.park.Box a) (v) : d.park.Sea (d.site v a).u :=
  (h.safe v).sea ha.label ha.time

theorem coast_at (ha : d.park.Box a) (v) :
    d.park.Coast d.i.south (d.site v a).u :=
  h.coast.sea _ (h.sea ha v)

theorem chart (ha : d.park.Box a) (v) :
    d.park.m.chart d.i.south (d.site v a).u = (d.ride v).f.Z a :=
  ((h.safe v).at_box ha).chart

theorem point (ha : d.Open a) (v) : d.park.m.point (d.site v a) = (d.half v).win.pos a :=
  (h.chart ha.box v).trans (d.pos ha v).symm

theorem ratio (ha : d.Open a) (v) :
    (d.piece v).water a = (d.site v a).u 2 / d.board.tide := by
  change d.park.b.level ((d.half v).win.pos a) / d.board.tide = _
  rw [d.pos ha, ← h.chart ha.box, (h.coast_at ha.box v).level]

theorem light (ha : (d.half v).light a ≠ 0) : (d.piece v).Hit a :=
  (h.pastel v).light_hit ha

theorem visible (ha : (d.half v).Visible a) : (d.piece v).Hit a := by
  rcases ha with ⟨_, he⟩ | he
  · exact (h.pastel v).haze_hit he.ne'
  · exact (lt_irrefl (0:K) he).elim

theorem ink_hit (ha : (d.piece v).Hit a) : (d.half v).ink a = 1 := by
  have m : |d.park.M₀ a| < 1.1 := (h.pastel v).depth ha.toLower
  have t : |d.park.σ a| < 3 := ha.time
  exact (d.ride v).ink_one d.board.tau (by ksolve [m]) (by ksolve [t])

theorem hit (ha : (d.piece v).Hit a) : d.Open a :=
  d.ink ((h.ink_hit ha).trans_ne one_ne_zero)

theorem ink_check (ha : (d.half v).Check a) : (d.half v).ink a = 1 := by
  rcases ha with ha|ha
  · exact h.ink_hit (h.visible ha)
  · exact Ride.tagged_ink (r := d.ride v) (τ := d.board.tau) ha

theorem check (ha : (d.half v).Check a) : d.Open a :=
  d.ink ((h.ink_check ha).trans_ne one_ne_zero)

/-! ### Aperture -/

theorem M_bounds (hr : (d.piece v).Root a.1) :
    0.0003 < d.park.M₀ a ∧ |d.park.M₀ a| < 1.1 :=
  ⟨hr.M, (h.pastel v).depth hr⟩

theorem open_of_root (hr : (d.piece v).Root a.1) (hs : |d.park.σ a| ≤ 2) :
    d.Open a :=
  ⟨lt_trans (h.M_bounds hr).2 (by ksolve []), by ksolve [hs]⟩

variable [GenericTheory] [ArcTheory] [IntegrationTheory] [D.Geo.MeridianTheory]

theorem deep (ha : d.Open a) (v) :
    |d.park.v (d.site v a).u - d.park.M₀ a + d.park.accel d.i / 2 * d.park.σ a ^ 2|
      ≤ d.park.ε 601 :=
  (h.safe v).deep ha.box

theorem tail (hr : (d.piece v).Hit a) : |d.park.σ a| ≤ 2 := by
  have ha := h.hit hr
  have w : 0.37 < (d.piece v).water a := hr.ratio
  rw [h.ratio ha] at w
  have w' : 0 < d.park.v (d.site v a).u := by
    unfold Park.v
    ks d.park [h.tide, w]
  ks d.park [w', h.M_bounds (a := a) hr.toLower, h.deep ha v, (h.safe v).pilot.accel d.i]

theorem core (hr : (d.piece v).Root a.1) (hs : |d.park.σ a| ≤ 0.01) :
    1 ≤ (d.piece v).water a := by
  have ha : d.Open a := h.open_of_root hr (by ksolve [hs])
  have w : 0.0002 ≤ d.park.v (d.site v a).u := by
    ks d.park [hs, h.M_bounds (a := a) hr, h.deep ha v, (h.safe v).pilot.accel d.i]
  rw [h.ratio ha]
  unfold Park.v at w
  ks d.park [w, h.small, h.tide]

/-- Towards the center on either shoulder the water level increases. -/
theorem shoulder {l t u} (hr : (d.piece v).Root l)
    (sides : (-2 ≤ d.park.σ (l, t) ∧ t ≤ u ∧ d.park.σ (l, u) ≤ -0.01) ∨
      (0.01 ≤ d.park.σ (l, u) ∧ u ≤ t ∧ d.park.σ (l, t) ≤ 2)) :
    (d.piece v).water (l, t) ≤ (d.piece v).water (l, u) := by
  simp only [Park.σ] at sides
  have ts : |t/d.park.L| ≤ 2 ∧ |u/d.park.L| ≤ 2 := by ksolve [sides, d.park.L_pos]
  have ht : d.Open (l, t) := h.open_of_root hr ts.1
  have hu : d.Open (l, u) := h.open_of_root hr ts.2
  rw [h.ratio ht, h.ratio hu]
  apply div_le_div_of_nonneg_right _ h.tide.le
  have f := (h.safe v).secant_x ht.box.label ht.box.time hu.box.time
  dsimp only at f
  rw [sq_sub_sq] at f
  unfold site
  dsimp only

  apply sub_nonpos.mp
  have b : 20*d.park.ε 602*d.park.L*|t-u| ≤
      d.park.accel d.i / 2 * ((t+u)*(t-u)) := by
    rw [← mul_assoc]
    rcases sides with s|s
    · rw [abs_of_nonpos (sub_nonpos.mpr s.2.1), mul_neg, ← neg_mul]
      apply mul_le_mul_of_nonpos_right _ (sub_nonpos.mpr s.2.1)
      ks d.park [s, (h.safe v).pilot.accel d.i]
    · rw [abs_of_nonneg (sub_nonneg.mpr s.2.1)]
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr s.2.1)
      ks d.park [s, (h.safe v).pilot.accel d.i]
  exact (add_le_iff_nonpos_left).mp ((le_abs_self _).trans (f.trans b))

theorem profile (v) : (d.piece v).Profile where
  toPastel := h.pastel v
  small := show d.park.L ≤ _ by ks d.park []
  tail := h.tail
  core := h.core
  left hr i j k := h.shoulder hr (.inl ⟨i, j, k⟩)
  right hr i j k := h.shoulder hr (.inr ⟨i, j, k⟩)

theorem aperture {e} (he : 0 ≤ e) (v) : (d.half v).shot.Aperture e :=
  let m := h.profile v
  { ink := (d.ride v).rect_tint d.board.tau 83 85 8.3 8.5
    stretch := m.pane.stretch
    extend z := h.ink_hit (h.light z.ne')
    extent := fun {a} ha => by
      have t := (d.ink (v := v) (a := a) (bright_pos ha).ne').box.time
      unfold Park.Time at t
      exact (Price.one.of_abs_le (by ks d.park [t])).mono (neg_nonpos.mpr he)
    shine := m.shine
    canvas := m.canvas
    hinge := m.pane.hinge
    light z := m.light_of_canvas z.ne'
    between := m.canvas_between
    switch z := m.switch z.ne'
    mono _ := m.pane.hinge_mono _
    plus := m.pane.plus
    minus := m.pane.minus
    antitone := m.pane.plus_mono
    monotone := m.pane.minus_mono
    guard_plus _ _ := m.pane.guard_plus
    guard_minus _ _ := m.pane.guard_minus }

end SetUp

/-! ### Token and calibration -/

/-- The uncompressed launch gradient. -/
theorem grad_phase (d : Player) (v l) : grad3
    (d.board.m.phase pen d.i d.board.t) l = (d.half v).guide.j l := by
  funext i
  let m := d.board.m
  have x := HasDifZ.id (x := l) (v := Pi.single i 1)
  let h := m.aim pen d.i d.board.t
  have y := ((x.apply 0).add ((x.apply 1).const_smul (h 1))).add ((x.apply 2).const_smul (h 2))
  have z := ((x.apply 2).pow 2).const_smul m.H
  have t := (y.add (z.mul (.const (2:K)⁻¹))).const_smul (m.b.pocketUnit^2)
  simp only [smul_eq_mul] at t
  unfold grad3 Stone.phase
  simp only [div_eq_mul_inv]
  rw [t.difZ]
  change _ = m.b.pocketUnit^2 * ![1, h 1, h 2 + m.H * l 2, h 3] i.castSucc
  congr 1
  fin_cases i <;> simp
  ring

namespace SetUp
variable (h : d.SetUp r)
include h

theorem ready : d.board.Ready r :=
  ⟨(h.safe 0).start le_rfl⟩

variable {b : ℝ} (hb : r ≤ b)
include hb

/-- Through the bid disc around the rectangle, no compression
of the fringe base occurs. -/
theorem phase_disc (ha : d.Open a) (v) {l} (hl : l ∈ disc b a.1) :
    (d.half v).fringe.base l = d.board.m.phase pen d.i d.board.t l := by
  change d.board.m.phase pen d.i d.board.t (d.fit (l, 0)).1 = _
  rw [d.fit_eq]
  constructor
  · have low : Low (r/100) d.park.L := h.ready.L_low
    have e : High b (l 2 - a.1 2) := (mem_disc.mp hl).apply _
    have f : High 0 (d.park.M₀ (l, 0) - d.park.M₀ a) := by
      simp only [Park.M₀, ← sub_div]
      zprice [low, e, hb, h.ready.valid]
    ksolve [ha.depth, f.abs_lt (b := 1) (by zprice [])]
  · simp [Park.σ]

theorem slope (ha : d.Open a) (v) {l} (hl : l ∈ disc b a.1) :
    grad3 (d.half v).fringe.base l = (d.half v).guide.j l := by
  rw [← d.grad_phase]
  funext i
  exact difZ_congr (Filter.mem_of_superset (disc_mem_nhdsZ b) fun _ hl' =>
    h.phase_disc hb ha v (disc_subset hl hl')) _

variable [ArcTheory] [ElemTheory]

theorem probe {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    (v : X → K) (l : X → Launch K) {x} (hl : Shade 0 x l) :
    let t := (d.half (v x)).fringe
    FairZ b x (fun y =>
      (d.half (v y)).fringe.probe (t.tile (l x)) (t.base (l x)) (l y)) := by
  let z := h.ready.valid
  have base := h.ready.fringe (fun y => d.b.nom (v y)) hl
  refine FairZ.mono (.pair ?_ (.pair ?_ (.pair ?_ (.pair ?_ ?_)))) hb
  · change FairZ _ _ (fun _ => (0:K)-0)
    rw [sub_self]
    exact .const z Price.zero
  · exact (base.sub (.const z _)).fair (by erw [sub_self]; exact .zero)
  all_goals exact .const z Price.zero

theorem fringe (ha : d.Open a) (v) :
    (d.half v).fringe.Ready b (d.half v).guide a.1 where
  wide := h.probe hb (fun _ => v) (fun l => l) (Shade.id a.1)
  slope l hl := by
    rw [h.slope hb ha v hl,
      show (d.half v).fringe.tilt l = 0 from rfl, zero_smul, add_zero]
  bias_j := dotProduct_zero _
  bias_tile := difZ_const _ _ _

theorem fringe_joint (v l) :
    Fringe.Joint b (fun u => (d.half u).fringe) v l :=
  ⟨h.probe hb Prod.fst Prod.snd (Shade.id (v, l)).snd⟩

variable [GenericTheory]

theorem token (ha : d.Open a) (v) :
    Token b (d.half v).bare.shot (d.half v).guide (d.half v).fringe a where
  toOverlay := ⟨rfl, rfl, rfl, rfl⟩
  pos := ha.near.mono fun _ ha' => d.pos ha' v
  guide := (h.safe v).ready ha.box hb
  fringe := h.fringe hb ha v

omit hb

theorem tension (ha : d.Open a) (v) :
    (d.ride v).Tension (d.half v).bare.shot a where
  sails := (h.safe v).toSails
  tile := rfl
  box := ha.box
  token := ha.near.mono fun _ ha' => ⟨_, _, h.token le_rfl ha' v⟩
  q := rfl
  p := rfl
  port := show (1:K)/10^6 ≤ _ by ksolve []

theorem head [LensTheory] (ha : d.Open a) (v) :
    (d.half v).shot.head 0 a = (d.ride v).f.train.heading a :=
  (h.token le_rfl ha v).facts.head

omit [ElemTheory] [ArcTheory] in
theorem inv_J {s} (ha : d.Open a) (v) (low : Low (s/4) d.park.L) :
    Price (-s/4) ((d.ride v).f.J ((d.ride v).f.pos a))⁻¹ := by
  apply price_size.mp
  rw [neg_div]
  apply low.inv.of_abs_le
  rw [abs_of_nonneg (size_nonneg _)]
  exact ((h.coast_at ha.box v).inv).trans (by ks d.park [])

variable [IntegrationTheory] [D.Geo.MeridianTheory] [LensTheory]

/-- The local Jacobian of window and guide is inexpensive. -/
theorem jac {s} (ha : d.Open a) (v) (low : Low (s/4) d.park.L) :
    Low s ((d.half v).guide.jac a).det := by
  rw [← (h.token le_rfl ha v).facts.core]
  exact (h.tension ha v).core_low (h.inv_J ha v low)

theorem seat {g : Gear} (plain : g.tiled = false) (cost : 0 ≤ g.cost)
    (low : Low g.η d.park.L) (w : r ≤ bid g)
    (ha : d.Open a) (v) : (d.half v).bare.Seat g a := by
  have tok := h.token w ha v
  have speed := (h.safe v).speed ha.box
  have unit := Iff.mp Set.mem_Icc h.coast.unit
  have L : Low (r/100) d.park.L := h.ready.L_low
  have ws : r ≤ ask g := by unfold bid ask at *; price [h.ready.valid, w]
  have nn := h.ready.valid.trans ws
  have ll : Low (min g.η (ask g)) d.park.L := by
    rcases le_total g.η (ask g) with q|q
    · rw [min_eq_left q]; exact low
    · rw [min_eq_right q]; exact L.mono (by price [ws, nn])
  refine ⟨tok.pos, tok.guide, tok.fringe,
    (h.tension ha v).center _ g nn cost (h.inv_J ha v (L.mono (by price [ws, nn]))) ?_ ?_,
    ?_, ?_, ?_⟩
  · exact ll.inv.of_abs_le (by unfold Park.U; ks d.park [unit])
  · exact ll.of_abs_le (by unfold Park.U; ks d.park [unit])
  · change Low _ ((d.ride v).f.train.heading a 0)
    exact (L.of_abs_le (le_trans (by change _ ≤ d.park.ε 603; ks d.park []) speed.1)).mono
      (by price [ws, nn])
  · simp [plain]
  · change Price 0 (Fin.tail ((d.ride v).f.Z a))
    rw [← h.chart ha.box v]
    apply price_size.mp
    apply (Price.ofNat 5).of_abs_le
    rw [abs_of_nonneg (size_nonneg _)]
    exact ((h.coast_at ha.box v).space).trans (le_abs_self _)

end SetUp

end

/-! ### Knitting, rendering and joint width -/

open Weft

def imprint : Hy (Issue ℝ) := issue d.b.print
def rawPiece (g : Hy (Cloth ℝ)) : Hy (Piece ℝ) := d.imprint.rawPiece d.i d.k g
def rawHalf (g : Hy (Cloth ℝ)) : Hy (Half ℝ) := d.imprint.rawHalf d.i d.k g
def τ : Hy ℝ := d.imprint.tau d.i
def thread := (d.p.annual d.b).u.thread paint d.i
def pattern := (d.p.annual d.b).pattern d.i
def ratio := d.b.slip.leaflet.ratio d.i.cell

/-- Additional inputs from implementing the year. -/
structure Plays (r : ℝ) : Prop extends d.SetUp r where
  joint (v) {a} : d.park.Box a → ∀ {e}, r ≤ e →
    Guide.Joint e (fun t => (d.ride t).f.train) v a
  lifts : Lifts (Function.uncurry d.b.nom)
  copy {v} {g : Hy (Cloth ℝ)} : Models (d.b.nom v) g →
    Piece.Copy r d.τ (d.piece v) (d.rawPiece g)
  mesh : 0 < d.thread.mesh
  link : d.thread.Link (d.imprint.spoolRaw d.i)
  tau_pos : 0 < d.board.tau
  cover {v a} : (d.piece v).Hit a →
    let f := d.half v
    ∃ b j, f.win.pos a = f.win.pos b ∧ 9/10 ≤ f.win.tag j b
  unique (v j) {a b} : let f := d.half v
    1/10 < f.win.tag j a → 1/10 < f.win.tag j b → f.win.pos a = f.win.pos b → a = b
  growth (v) {a} : let f := d.half v
    f.win.Tagged a → size a ≤ (1 + |f.win.pos a 0| + f.tau⁻¹)^2

/-- Playing it at specific fees. -/
structure Funded (r : ℝ) (g : Gear) : Prop extends d.Plays r where
  tau : ExactPrice g.pitch d.board.tau
  port : g.port = 1 / 10^6
  offset : 0 ≤ g.offset
  plain : g.tiled = false
  ratio_eq : g.ratio = d.ratio
  spacing : ExactPrice g.stitch d.thread.mesh
  stitch : 0 ≤ g.stitch
  cost : 0 ≤ g.cost
  low : Low g.η d.park.L
  pays : r ≤ bid g
  colors : d.board.Colors (bid g)

/-- The geometry and phase match at duplicate positions. -/
structure Returns : Prop where
  echo (v) {a b} : d.Open a → d.Open b →
    let f := d.half v
    f.win.pos a = f.win.pos b → f.Echo a b
  dub (v) {a b} : d.Open a → d.Open b →
    let f := d.half v
    f.win.pos a = f.win.pos b → ∀ g : Gear, g.ratio = d.ratio → f.bare.Dub g a.1 b.1

variable {d} {r : ℝ}

namespace Plays
variable (h : d.Plays r)
include h

theorem lace : Laces d.pattern d.thread :=
  woven_laces h.link h.mesh.ne'

variable [ShootAPI]

theorem render {v} {m : Hy (Cloth ℝ)} (hm : Models (d.b.nom v) m) :
    (d.half v).Render (d.rawHalf m) :=
  let c := h.copy hm
  let p := woven_link h.link h.mesh.ne'
  let f : (d.piece v).Fitted r := (h.safe v).fitted d.board.tau
  {
    bare := {
      hit := .of_forall rfl
      tau := c.tau
      port := (Reads.one).div ((Reads.ofNat 10).pow _) (by norm_num)
      window := c.tau
      origin := .zero
      metric := hm
      guide_q := c.q
      guide_lead := c.lead
      guide_j := c.j
      tile := fun _ _ _ _ => .zero
      base := c.base
      tilt := fun _ _ _ _ => .zero
      focus := fun _ _ _ _ => .zero
      bias := fun _ _ _ _ => .zero
      pos := c.pos f
      q := fun _ _ _ _ => c.gauge
      p := fun _ _ _ _ => c.tick
      knit := p.knit
      fine := p.fine }
    tag := c.tag
    ink := c.ink
    light := c.light f
    flag := fun _ _ _ _ => .zero
    canvas := c.canvas f
    hinge := c.hinge
    plus := c.plus
    minus := c.minus
    shine := c.shine }

/-- Use simultaneous rendering to lift any modeled player field. -/
theorem lift {X Y A B : Type} [Reps X A] [Reps Y B]
    {f : K × X → Y} (get : Half ℝ → A → B)
    (hf : ∀ {v} {m : Hy (Half ℝ)}, (d.half v).Render m →
      (∀ i, Models ((d.half v).haze i) (m.haze i)) → Models (fun x => f (v, x)) (get m)) :
    Lifts f := by
  obtain ⟨g, t⟩ := h.lifts
  refine ⟨(fun z => get (d.imprint.rawHalf d.i d.k (fun x => g (z.1, x))) z.2), ?_⟩
  intro ⟨v, x⟩ _ z hz
  have u : Models (d.b.nom v) (fun y => g (z.1, y)) :=
    fun _ _ _ hr => t trivial (hz.fst.pair hr)
  exact hf (h.render u) (fun _ => (h.copy u).haze ((h.safe v).fitted d.board.tau)) trivial hz.snd

omit [ShootAPI] in
theorem tube (v a) : (d.half v).win.pos a ∈ d.park.b.tube :=
  (h.safe v).tube (d.fit_box a) mem_disc_self

theorem win [ArcTheory] [ElemTheory] (z : K × Coord K) :
    Shade (1e11*r) z (fun y => (d.half y.1).win.pos y.2) :=
  let ⟨_, u⟩ := (h.safe z.1).ready (d.fit_box z.2) le_rfl
  h.ready.pos (Shade.id z).snd d.b.nom (Shade.id z).fst u
    (h.joint z.1 (d.fit_box z.2) le_rfl)

end Plays

namespace Funded
variable {g : Gear} (h : d.Funded r g)
include h

theorem b_nn : 0 ≤ bid g := h.colors.nonneg

theorem room : 1e12*r + 3*bid g ≤ ask g := by
  have a := h.b_nn
  have b := h.pays
  unfold bid ask at *
  price [a, b]

theorem left : r ≤ ask g := by price [h.ready.valid, h.pays, h.room]

theorem nn : 0 ≤ ask g := h.ready.valid.trans h.left

theorem baseFit (v) : (d.half v).bare.BaseFit g where
  hit := rfl
  origin := rfl
  window := rfl
  tau_pos := h.tau_pos
  tau := h.tau
  port := h.port.symm
  port_pos := show (0:K) < 1/10^6 by ksolve []
  port_small := le_rfl
  port_low := (by zprice [] : Low 0 (1/10^6 : K)).mono (le_min h.nn (by price [h.offset]))
  plain _ := ⟨rfl, rfl, rfl, rfl⟩
  bias _ := Price.zero

theorem paid : d.pattern.Paid g.stitch (ask g) := by
  have red := (Set.mem_Icc.mp h.coast.red)
  have unit := (Set.mem_Icc.mp h.coast.unit)
  have L : Low (r/100) d.park.L := h.ready.L_low
  have pr : Price (-(r/100)) d.park.b.red := L.inv.of_abs_le (by ks d.park [red])
  have pu : Price (-(r/100)) d.park.b.pocketUnit := L.inv.of_abs_le (by ks d.park [unit])
  have lr : Low (r/100) d.park.b.red := L.of_abs_le (by ks d.park [red])
  have lu : Low (r/100) d.park.b.pocketUnit := L.of_abs_le (by ks d.park [unit])
  let y := d.park.b.pocketUnit / (2*K.pi)
  let c : Fin 3 → K := ![d.park.b.red * y, y / 3, 1]
  have cols : ∀ j, Price (-ask g) (c j) := by
    intro j
    fin_cases j <;> simp [c, y] <;> zprice [pr, pu, h.left, h.nn]
  refine h.lace.paid h.stitch h.mesh h.spacing ?_ ?_
  · apply price_matrix_iff.mpr
    intro i j
    change Price _ ((Matrix.diagonal c) i j)
    rw [Matrix.diagonal_apply]
    split
    · exact cols _
    · exact Price.zero
  · change Low _ (Matrix.diagonal c).det
    simp [Matrix.det_diagonal, c, Fin.prod_univ_three, y]
    zprice [lr, lu, h.left, h.nn]

variable [ShootAPI] [ArcTheory] [ElemTheory]

theorem platform : Half.Platform g (fun v => (d.half v).bare) where
  tau _ _ := Eq.refl (d.b.slip.leaflet.tau d.i.cell)
  guide_q := h.lift (·.bare.guide.q) (fun e _ => e.bare.guide_q)
  guide_lead := h.lift (·.bare.guide.lead) (fun e _ => e.bare.guide_lead)
  guide_j := h.lift (·.bare.guide.j) (fun e _ => e.bare.guide_j)
  tile := uniform_const 0
  tilt := uniform_const 0
  focus := uniform_const 0
  bias := uniform_const 0
  q := uniform_const (d.piece 0).gauge
  p := uniform_const (d.piece 0).tick
  base := ⟨h.lift (·.bare.fringe.base) (fun e _ => e.bare.base), fun z =>
    ((h.ready.fringe (d.b.nom ∘ Prod.fst) (Shade.id z).snd).mono h.pays).hol⟩
  pos := ⟨h.lift (·.bare.win.pos) (fun e _ => e.bare.pos), fun z =>
    ((h.win z).mono (by price [h.room, h.b_nn, h.ready.valid])).hol⟩
  knit := d.pattern.uniform_knit
  fine := d.pattern.uniform_fine

variable [GenericTheory] [IntegrationTheory] [D.Geo.MeridianTheory] [LensTheory]

omit [ShootAPI] in
theorem groom (echo : d.Returns) (v) : (d.half v).Groom g where
  fit := h.baseFit v
  seat ha := h.seat h.plain h.cost h.low h.pays (d.ink (bright_pos ha).ne') v
  grid _ := h.paid.grid rfl _
  aperture := h.aperture h.nn v
  between := (h.profile v).light_between
  light := (h.pastel v).light
  flag _ := ⟨le_rfl, zero_le_one⟩
  haze _ := (h.pastel v).haze
  mark _ _ := ⟨le_rfl, zero_le_one⟩
  tag := (d.ride v).tag_tint d.board.tau
  haze_light _ _ ha := (h.profile v).haze_of_light ha.ne'
  haze_mark ha := (lt_irrefl (0:K) ha).elim
  flag_mark ha := (lt_irrefl (0:K) ha).elim
  mark_light := by simp [h.plain]
  plain _ := ⟨rfl, rfl⟩
  check := h.ink_check
  echo ha hb := echo.echo v (h.check ha) (h.check hb)
  dub ha hb e :=
    echo.dub v (h.hit (h.light ha.ne')) (h.hit (h.light hb.ne')) e g h.ratio_eq
  cover ha := h.cover (h.visible ha)
  unique := h.unique v
  growth := h.growth v

/-- Through snapshots and jointly. -/
theorem broad (echo : d.Returns) : Half.Broad g d.half where
  groom := h.groom echo
  platform := h.platform
  atSeat ha := ⟨(h.joint _ (d.ink (bright_pos ha).ne').box h.pays).launch,
    h.fringe_joint h.pays _ _⟩
  thread _ := h.paid.thread (fun _ => rfl) (.inl (fun _ => rfl)) _ _
  flag := uniform_const 0
  mark _ := uniform_const 0
  tag i :=
    ⟨h.lift (·.win.tag i) (fun e _ => e.tag i), fun z =>
      ((h.ready.tag (d.b.nom ∘ Prod.fst) (Shade.id z).snd i).mono h.left).hol⟩
  ink :=
    ⟨h.lift (·.ink) (fun e _ => e.ink), fun z =>
      ((h.ready.ink (d.b.nom ∘ Prod.fst) (Shade.id z).snd).mono h.left).hol⟩
  hinge :=
    ⟨h.lift (·.hinge) (fun e _ => e.hinge), fun z =>
      ((h.ready.hinge (d.b.nom ∘ Prod.fst) (Shade.id z).snd).mono h.left).hol⟩
  plus :=
    ⟨h.lift (·.plus) (fun e _ => e.plus), fun z =>
      ((h.ready.plus (d.b.nom ∘ Prod.fst) (Shade.id z).snd).mono h.left).hol⟩
  minus :=
    ⟨h.lift (·.minus) (fun e _ => e.minus), fun z =>
      ((h.ready.minus (d.b.nom ∘ Prod.fst) (Shade.id z).snd).mono h.left).hol⟩
  shine :=
    ⟨h.lift (·.shine) (fun e _ => e.shine), fun z =>
      ((h.ready.shine (d.b.nom ∘ Prod.fst) (Shade.id z).snd h.colors).mono
        (by price [h.room, h.b_nn, h.ready.valid])).hol⟩
  canvas :=
    ⟨h.lift (·.canvas) (fun e _ => e.canvas), fun z =>
      ((h.ready.canvas (d.b.nom ∘ Prod.fst) (Shade.id z).snd h.colors
        (h.win z) (h.tube z.1 z.2)).mono h.room).hol⟩
  light :=
    ⟨h.lift (·.light) (fun e _ => e.light), fun z =>
      ((h.ready.light (d.b.nom ∘ Prod.fst) (Shade.id z).snd h.colors
        (h.win z) (h.tube z.1 z.2)).mono h.room).hol⟩
  haze i :=
    ⟨h.lift (·.haze i) (fun _ e => e i), fun z =>
      ((h.ready.haze (d.b.nom ∘ Prod.fst) (Shade.id z).snd h.colors
        (h.win z) (h.tube z.1 z.2)).mono h.room).hol⟩

end Funded

variable [TransferTheory] [FilterTheory] [ArcTheory] [D.Geo.MeridianTheory]

/-- Linking the mask parameters: in particular the raw and read
lattices and aims correspond. -/
theorem link
    (h : d.park.m.Link d.imprint.m)
    (leaf : d.b.slip.leaflet.Link d.imprint.y)
    (good : d.b.slip.leaflet.Good d.b.slip.year)
    (delta : Reads d.b.slip.dial.Δ d.imprint.dial.Δ)
    (charts : d.park.m.Charts r) (fine : Fine r d.τ) :
    d.thread.Link (d.imprint.spoolRaw d.i) := by
  have pi := (Reads.ofNat 2).mul Reads.pi_const
  have n : 2*K.pi ≠ 0 := mul_ne_zero (by norm_num) K.pi_pos.ne'
  have f := h.unit.div pi n
  have a := h.aim charts d.i fine (delta.pow 2)
  refine ⟨?_, ?_, leaf.knob good _ _⟩
  · intro i j
    by_cases e : i = j
    · subst j
      fin_cases i
      · exact h.ann.red.mul f
      · exact f.div (.ofNat 3) (by norm_num)
      · exact .one
    · change Reads ((Matrix.diagonal _) i j) ((Matrix.diagonal _) i j)
      simp only [Matrix.diagonal_apply_ne _ e]
      exact .zero
  · intro i
    have g := ((leaf.ratio good d.i.cell).mul h.unit).mul pi
    fin_cases i
    · exact g.div h.ann.red h.red_ne
    · exact ((Reads.ofNat 3).mul g).mul (a 1)
    · exact .zero

end Player
end

/-! ## Echoes

Echoes under axial motions, duplicate echoes in particular.
All reprise criteria come from the same shift, comparing two
sides whose pocket charts translate after the motion. See
also ADS rattach (prefixes).
-/

open Ultra ZoomCalc DSL Geod
open scoped Matrix

variable [Zoom]

variable [Request] [Design] [Forecast] [Block]

namespace Player
open Rotate Stave Silo Weft

/-- Same side or the opposite side. -/
def side (d : Player) (e : Bool) : Player := {d with i.south := e}

variable (d : Player) (e : Bool)

theorem side_board : (d.side e).board = {d.board with i.south := e} := rfl

omit [Request] [Design] [Forecast] [Block] in
private theorem fringe_aux (m : Stone K) (i : Seat) (t : K) (g g' : Background K) (τ τ' : K) :
    (Pane.mk m paint {i with south := e} t g' τ').fringe =
      (Pane.mk m paint i t g τ).fringe := rfl

theorem side_fringe (v w) :
    ((d.side e).half w).fringe = (d.half v).fringe :=
  fringe_aux e d.park.m d.i (d.b.slip.dial.Δ^2) (d.b.nom v) (d.b.nom w)
    (d.b.slip.leaflet.tau d.i.cell) (d.b.slip.leaflet.tau (d.side e).i.cell)

theorem side_pattern : (d.side e).pattern = d.pattern := rfl

/-- The relation supplied by a chart shift in the geometry. -/
structure Shift (r : ℝ) (i : Iso) (D : Launch K) (v w : K) : Prop where
  left : d.Plays r
  right : (d.side e).Plays r
  nom : NomMatch i Set.univ (d.b.nom v) (d.b.nom w)
  zero : D 2 = 0
  chart {u} : d.park.Sea u →
    d.park.m.chart e (u + pack D 0) = i.pos (d.park.m.chart d.i.south u)
  launch (l) : let f := (d.half v).guide; let g := ((d.side e).half w).guide
    g.q (l+D) = i.pos (f.q l) ∧ g.lead (l+D) = i.m *ᵥ f.lead l ∧ g.j (l+D) = f.j l

/-- Integral in lattice coordinates. -/
def Period (D : Launch K) := ∀ j, IntK ((d.thread.frame *ᵥ D) j)

theorem period_zero : d.Period 0 := by simp [Period]

section
variable {d e} {r : ℝ} {i : Iso} {D : Launch K} {v w : K}

namespace Shift
variable (h : d.Shift e r i D v w)
include h

theorem fit (a) : d.fit (a + (D, 0)) = d.fit a + (D, 0) :=
  (d.ride 0).fit_shift d.board.tau a h.zero

/-- Phase shift, also before restricting to the aperture. -/
theorem base (l) :
    (d.half v).fringe.base (l + D) = (d.half v).fringe.base l +
      d.park.U * (D 0 + d.park.m.aim pen d.i d.board.t 1 * D 1) := by
  change d.park.m.phase pen d.i d.board.t (d.fit (l + D, 0)).1 =
    d.park.m.phase pen d.i d.board.t (d.fit (l, 0)).1 + _
  have a := h.fit (l, 0)
  rw [Prod.mk_add_mk, add_zero] at a
  rw [a]
  simp only [Stone.phase, Prod.fst_add, Pi.add_apply, h.zero, add_zero]
  change _ = _ + d.park.m.b.pocketUnit^2 * _
  ring

theorem fringe (l) :
    (d.half v).fringe.Match ((d.side e).half w).fringe l D := by
  rw [d.side_fringe e v w]
  refine ⟨0, fun k _ => ?_⟩
  rw [Fringe.probe, Fringe.probe, h.base l, h.base k, add_sub_add_right_eq_sub]
  rfl

theorem echo_launch (l) :
    (d.half v).bare.EchoLaunch i ((d.side e).half w).bare l (l+D) := by
  have a := h.launch l
  refine ⟨a.1, a.2.1, a.2.2, rfl, rfl, ?_, ?_, ?_⟩
  · rw [add_sub_cancel_left]; exact h.fringe l
  · exact .of_forall fun z => by
      change d.pattern.knit _ - d.pattern.knit _ = d.pattern.knit _ - d.pattern.knit _
      simp only [Pattern.knit_add, add_sub_cancel_left]
  · exact .of_forall fun z => by
      change d.pattern.fine _ - d.pattern.fine _ = d.pattern.fine _ - d.pattern.fine _
      simp only [Pattern.fine_add, add_sub_cancel_left]

theorem mask (l) :
    d.ratio * (d.half v).fringe.base (l + D) - d.ratio * (d.half v).fringe.base l =
    d.thread.mask ⬝ᵥ (d.thread.frame *ᵥ D) := by
  rw [h.base, ← mul_sub, add_sub_cancel_left]
  change _ = d.park.m.mask pen d.i d.board.t d.ratio ⬝ᵥ (d.park.m.lattice pen *ᵥ D)
  have red : d.park.m.b.red ≠ 0 := by
    have rr : 1 ≤ d.park.m.b.red := h.left.coast.red.1
    exact (lt_of_lt_of_le zero_lt_one rr).ne'
  have pi : pen.pi ≠ 0 := K.pi_pos.ne'
  change _ * (d.park.m.b.pocketUnit^2 * _) = _
  simp [Stone.mask, Stone.lattice, dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal]
  field_simp

theorem repeats (p : d.Period D) (l) :
    (d.half v).bare.Repeat d.ratio ((d.side e).half w).bare l (l+D) := by
  have m : d.Period (l + D - l) := by rw [add_sub_cancel_left]; exact p
  refine ⟨?_, h.left.lace.knit m, h.left.lace.fine m ?_⟩
  · change IntK (0 / _ - 0 / _)
    simp
  · rw [add_sub_cancel_left]
    exact h.mask l

/-- Window position follows the motion, even after compression. -/
theorem follows (a) :
    Motion.Match ⟨i.m, i.a⟩ r (d.half v).guide ((d.side e).half w).guide a D where
  det := by
    have t := congrArg Matrix.det i.orth
    rw [Matrix.det_mul, Matrix.det_one] at t
    exact right_ne_zero_of_mul (t.trans_ne one_ne_zero)
  price := i.price_m.mono (neg_nonpos.mpr h.left.ready.valid)
  launch := ⟨0, fun l _ => h.launch l⟩
  metric _ _ := ⟨0, fun x _ => by
    change d.b.nom v x = i.mᵀ * d.b.nom w (i.pos x) * i.m
    rw [h.nom (Set.mem_univ x), ← mul_assoc, ← mul_assoc, i.orth, one_mul,
      mul_assoc, i.orth, mul_one]⟩

variable [MatchAPI]

theorem pos (a) :
    ((d.side e).half w).win.pos (a + (D, 0)) = i.pos ((d.half v).win.pos a) := by
  change ((d.side e).half w).guide.Z (d.fit _) = _
  rw [h.fit]
  obtain ⟨_, ready⟩ := (h.left.safe v).ready (d.fit_box a) le_rfl
  have f : (d.side e).park.Box (d.fit a + (D, 0)) := by
    rw [← h.fit]; exact d.fit_box _
  obtain ⟨_, ready'⟩ := (h.right.safe w).ready f le_rfl
  exact congrArg Prod.fst ((h.follows _).ride ready ready' _ mem_disc_self)

theorem level (a) :
    d.park.b.level (((d.side e).half w).win.pos (a + (D, 0))) =
      d.park.b.level ((d.half v).win.pos a) := by
  rw [h.pos]
  let u := (d.site v (d.fit a)).u
  have hu : d.park.Sea u := h.left.sea (d.fit_box _) v
  have depth : (u + pack D 0) 2 = u 2 := by
    change _ + D 2 = _
    rw [h.zero, add_zero]
  have hu' : d.park.Sea (u + pack D 0) := by unfold Park.Sea; rw [depth]; exact hu
  have x : d.park.m.chart d.i.south u = (d.half v).win.pos a :=
    h.left.chart (d.fit_box a) v
  rw [← x, ← h.chart hu, (h.left.coast.sea _ hu').level, (h.left.coast.sea _ hu).level, depth]

omit [MatchAPI] in
theorem M (l) : (d.piece v).M (l+D) = (d.piece v).M l := by
  unfold Pane.M
  rw [Pi.add_apply, h.zero, add_zero]

omit [MatchAPI] in
theorem basecoat (q t x y l) :
    (d.piece v).base q t x y (l+D) = (d.piece v).base q t x y l := by
  simp only [Piece.base, h.M]

theorem coat (q t x y s z l u) :
    ((d.side e).piece w).coat q t x y s z (l+D, u) =
      (d.piece v).coat q t x y s z (l, u) := by
  have k := h.level (l, u)
  rw [Prod.mk_add_mk, add_zero] at k
  simp only [Piece.coat, Piece.ratio]
  change (d.piece v).base _ _ _ _ (l+D) * _ * _ = _
  rw [h.basecoat]
  erw [k]
  rfl

theorem echo_paint (l u) :
    (d.half v).EchoPaint ((d.side e).half w) (l, u) (l+D, u) where
  haze _ := h.coat ..
  mark _ := rfl
  flag := rfl
  light := h.coat ..
  shine := h.basecoat ..
  plus := rfl
  minus := rfl
  canvas := h.coat ..
  hinge := rfl

/-- All the reprise criteria at once. -/
theorem reprise {int : Prop} (p : int → d.Period D) (b : K) :
    (d.half v).reprise i int d.ratio (fun _ => b) (fun _ => b)
      ((d.side e).half w) D :=
  fun l u _ => ⟨h.echo_paint l u, h.echo_launch l, fun m => h.repeats (p m) l, rfl⟩

end Shift

namespace Shift
variable (h : d.Shift d.i.south r .ident D v v)
include h

theorem echo [MatchAPI] (l u) :
    (d.half v).Echo (l, u) (l+D, u) where
  snd := rfl
  light s := (h.echo_paint l s).light.symm
  flag := rfl
  haze s := ((h.echo_paint l u).haze s).symm
  mark _ := rfl
  ink s := by
    change (d.piece v).ink (l, s) = (d.piece v).ink (l+D, s)
    simp only [Pane.ink, Pane.rect, h.M]
    rfl
  shine := (h.echo_paint l u).shine.symm
  canvas := (h.echo_paint l u).canvas.symm
  hinge := rfl
  plus _ := rfl
  minus _ := rfl

theorem dub (p : d.Period D) (l) {g : Gear} (m : g.ratio = d.ratio) :
    (d.half v).bare.Dub g l (l+D) := by
  have u := h.repeats p l
  refine ⟨⟨0, ?_⟩, (h.echo_launch l).fringe, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _
    obtain ⟨a, b, c⟩ := h.launch k
    rw [Iso.pos_ident] at a
    rw [Iso.m_ident, Matrix.one_mulVec] at b
    rw [add_sub_cancel_left]
    exact ⟨a, b, c⟩
  · rw [← neg_sub]
    exact u.theta.neg
  · intro j; rw [← neg_sub]
    exact (u.knit j).neg
  · rw [m, ← neg_sub]
    exact u.mask.neg
  · intro k _
    change d.pattern.knit _ - d.pattern.knit _ = d.pattern.knit _ - d.pattern.knit _
    simp only [Pattern.knit_add, add_sub_cancel_left]
  · intro k _
    change d.pattern.fine _ - d.pattern.fine _ = d.pattern.fine _ - d.pattern.fine _
    simp only [Pattern.fine_add, add_sub_cancel_left]

end Shift

theorem returns_of_shifts [MatchAPI]
    (s : ∀ v, ∀ {a b}, d.Open a → d.Open b →
      (d.half v).win.pos a = (d.half v).win.pos b →
      ∃ D, b = (a.1 + D, a.2) ∧ d.Period D ∧ d.Shift d.i.south r .ident D v v) :
    d.Returns where
  echo v _ _ ha hb eq :=
    let ⟨_, u, _, t⟩ := s v ha hb eq
    u.symm ▸ t.echo _ _
  dub v _ _ ha hb eq _ m :=
    let ⟨_, u, p, t⟩ := s v ha hb eq
    u.symm ▸ t.dub p _ m

/-- Lattice criterion, i.e. the time and longitude displacements
are integral in turns. -/
theorem period_of_turns
    (time : IntK (d.park.b.red * (d.park.b.pocketUnit / (2*K.pi)) * D 0))
    (axis : IntK (d.park.longitude (D 1) / (2*K.pi)))
    (zero : D 2 = 0) : d.Period D := by
  intro j
  change IntK ((d.park.m.lattice pen *ᵥ D) j)
  simp only [Stone.lattice, Matrix.mulVec_diagonal]
  fin_cases j
  · exact time
  · change IntK (d.park.b.pocketUnit / (2*K.pi) / 3 * D 1)
    convert axis using 1
    unfold Park.longitude
    ring
  · change IntK (1 * D 2)
    rw [zero, mul_zero]
    exact .zero

end

/-! ## A year -/

def gear (d : Player) (t : Toll) :=
  t.gear d.b.slip.year d.b.slip.leaflet d.i.cell (1/10^6) false

/-- Additional rates for the annual use. -/
structure Ready (d : Player) (w : ℝ) (t : Toll) :
    Prop extends d.Funded w (d.gear t) where
  band : Low (ask (d.gear t)) (d.park.ε 630)
  lowL : Low (t.η/100/4) d.park.L
  rate (v) {a} : d.park.Box a → ∀ {u}, Price 0 u →
    Price (-t.η/100) (difZ (fun z : K × Coord K => (d.ride z.1).f.Z z.2) (v, a) u)

variable {d} {v : K} {r : ℝ}

theorem Ready.sharp {t} (h : d.Ready r t)
    [GenericTheory] [IntegrationTheory] [D.Geo.MeridianTheory] [LensTheory]
    [ArcTheory] [ElemTheory] :
    Half.SharpThrough (d.gear t) d.half := by
  intro v a ha
  have k := h.hit (h.light ha.ne')
  exact ⟨h.rate v k.box, h.jac k v h.lowL⟩

/-- Changing the crop doesn't affect a tip at or above even the flood tide. -/
def cut (d : Player) (k : Crop) : Player := {d with k}

omit [Request] [Design] [Forecast] [Block] in
private theorem tip_aux (x : Pane K) (height gap t t' : K) (w : Pattern K) {a z}
    (kit : x.k.Pastel) (ht : 0 < t) (ht' : 0 < t') (u : t ≤ z) (u' : t' ≤ z)
    (ha : z ≤ x.m.b.level (x.pos a)) :
    let f (s) := ((Piece.mk x height gap s).blank w).fly
    (f t).Tip (f t') a := by
  let p (s) := Piece.mk x height gap s
  have r : 1 ≤ (p t).ratio (x.pos a) := (one_le_div ht).mpr (u.trans ha)
  have r' : 1 ≤ (p t').ratio (x.pos a) := (one_le_div ht').mpr (u'.trans ha)
  have c (m n i j) {y b} (yb : y < b) (hb : b ≤ 1) :
      (p t).coat m n i j y b a = (p t').coat m n i j y b a := by
    unfold Piece.coat
    erw [kit.up_one yb (hb.trans r), kit.up_one yb (hb.trans r')]
    rfl
  refine ⟨c _ _ _ _ ?_ ?_, rfl, rfl, c _ _ _ _ ?_ ?_, rfl, .refl ..,
    fun _ => Filter.EventuallyEq.rfl⟩ <;> ksolve []

theorem SetUp.tip (h : d.SetUp r) {k r'} (h' : (d.cut k).SetUp r') {a}
    (ha : d.park.ε 630 ≤ d.park.b.level ((d.half v).win.pos a)) :
    (d.half v).Tip ((d.cut k).half v) a :=
  let u := (d.p.annual d.b).u
  tip_aux (d.p.pane d.b d.i v)
    (u.m.height paint (u.tau d.i) d.i) u.dial.Δ
    (u.tide d.k) (u.tide k) d.pattern
    (h.pastel v).kit h.tide h'.tide h.small h'.small ha

end Player

open Rotate Stave Silo
open scoped Short

def Ground.player (p : Ground) (b : Brochure) (i : Seat) (k : Crop) : Player :=
  ⟨p, b, i, k⟩

variable [AlmanacTables] [Desk] [Calendar]
variable [Aperture] [Vista] [Bell]

/-- Kit for one year. -/
structure Gala (p : Ground) (j : ℤ) (b : Brochure) (w : ℝ) : Prop
    extends Event p.toProvince j b w where
  flood : Reads (p.park.ε 630) (issue b.print).flood
  plays (i k) : (p.player b i k).Plays (fare w)
  site (i k v) {a} : p.park.Box a → p.park.Near ((p.player b i k).site v a)
  returns (i k) : (p.player b i k).Returns
  spin (i k t z) {u v} : NomMatch (.az t z) Set.univ (b.nom u) (b.nom v) →
    ∃ D, (p.player b i k).Shift i.south (fare w) (.az t z) D u v ∧
      (looped t z → (p.player b i k).Period D)
  rev (i k) {u v} : NomMatch .rev Set.univ (b.nom u) (b.nom v) →
    (p.player b i k).Shift (!i.south) (fare w) .rev 0 u v
  ready (i) {k t} : Fees t j b.slip w k 3 → (p.player b i k).Ready (fare w) t

variable [PiecerAll]

def label (a : Take) (e : Bool) := Seat.ofColor a.color e
def lead (p : Ground) (a : Take) (e : Bool) :=
  p.player a.b (label a e) a.crop

omit [Block] [PiecerAll] [Aperture] [Vista] [Bell] [AlmanacTables] [Desk] [Calendar] in
theorem label_south (a : Take) (e) : (label a e).south = e := Seat.south_ofColor ..

omit [Block] [PiecerAll] [Aperture] [Vista] [Bell] [AlmanacTables] [Desk] [Calendar] in
theorem label_side (a : Take) (e f) : {(label a e) with south := f} = label a f := by
  unfold label Seat.ofColor Seat.ofNum
  split <;> rfl

/-- A take at the gala. -/
structure Appears (p : Ground) (j : ℤ) (w : ℝ) (a : Take) : Prop
    extends Gala p j a.b w where
  role : a.role = .rim
  acts : a.plays

variable [Show] [Cast] [Fit]

namespace Appears
variable {p : Ground} {j : ℤ} {w : ℝ} {a : Take} (h : Appears p j w a)
include h

theorem slot (e) : Slot a (label a e) := Slot.of_plays h.role h.acts e

theorem cell (e) : a.cell = (label a e).cell := by
  rw [Take.cell, h.role, (h.slot e).color]; rfl

theorem half (e) : a.half e = (lead p a e).half := by
  have u := (h.slot e).half h.toEvent
  rw [label_south] at u
  exact u

theorem band : a.band = fun _ _ => p.park.ε 630 :=
  funext fun _ => funext fun _ => (h.slot false).band h.toEvent ..

theorem gear (e t) : a.gear t = (lead p a e).gear t := by
  rw [Take.gear, h.cell e, h.half, h.role]
  rfl

theorem ratio (e) : a.ratio = (lead p a e).ratio := by
  rw [Take.ratio, h.cell e]
  rfl

theorem tau (e v) : (a.half e v).tau = a.tau := by
  rw [Take.tau, h.half, h.cell e]
  rfl

theorem port : (a.stave 0).port = 1/10^6 := by
  change (a.half false 0).port = _
  rw [h.half]; rfl

omit [Show] [Cast] [Fit] in
theorem plays_lead (e) : (lead p a e).Plays (fare w) :=
  h.plays ..

theorem read_band (v) (l : Hy (Ledger ℝ)) :
    Models (a.band v) (((Piecer.piece a.role).deckRaw a.b.print l a.color).band a.crop) := by
  rw [h.band, h.role, cast_piece]
  exact fun _ _ _ _ => h.flood

theorem render [ShootAPI] {v} {l : Hy (Ledger ℝ)} (m : (a.b.ledger v).Link l) (e) :
    (a.half e v).Render
      (((Piecer.piece a.role).deckRaw a.b.print l a.color).half a.crop e) := by
  rw [h.half, h.role, cast_piece]
  exact (h.plays_lead _).render m.nom

/-- Opposite halves cannot both have light at a point. -/
theorem only {e f v c d}
    (hc : 0 < (a.half e v).light c) (hd : 0 < (a.half f v).light d)
    (u : (a.half e v).win.pos c = (a.half f v).win.pos d) : e = f := by
  rw [h.half] at hc hd
  rw [h.half, h.half] at u
  have l := h.plays_lead e
  have r := h.plays_lead f
  have c' := l.hit (l.light hc.ne')
  have d' := r.hit (r.light hd.ne')
  rw [← l.point c', ← r.point d'] at u
  have t : (label a e).south = (label a f).south :=
    (l.coast.only (h.site _ _ _ c'.box) (h.site _ _ _ d'.box) u).2.1
  rwa [label_south, label_south] at t

theorem duo (v g) : Half.Duo g (fun e => a.half e v) where
  disjoint _ u hc hd := by cases h.only (bright_pos hc) (bright_pos hd) u
  agree _ u := by
    rw [h.half] at u
    exact (lt_irrefl (0:K) u).elim

omit [Show] [Cast] [Fit] in
theorem ready_lead {t} (fees : Fees t j a.b.slip w a.crop 3) (e) :
    (lead p a e).Ready (fare w) t :=
  h.ready _ fees

theorem solo [GenericTheory] [IntegrationTheory] [D.Geo.MeridianTheory] [LensTheory]
    [ArcTheory] [ElemTheory] [ShootAPI]
    {t} (fees : Fees t j a.b.slip w a.crop 3) : a.Solo t where
  fit := {
    fee := rfl
    broad e := by
      change Half.Broad (a.gear t) (a.half e)
      rw [h.gear e, h.half]
      exact (h.ready_lead fees e).broad (h.returns ..)
    duo v := h.duo v _
    metric e v := by
      change (a.half e v).guide.g = _
      rw [h.half]; rfl
    lifts := by rw [h.band]; exact .const _
    band := by
      rw [h.band]
      intro v e c _
      let f := h.ready_lead fees e
      have low : Low (ask (a.gear t)) (p.park.ε 630) := by rw [h.gear e]; exact f.band
      exact ⟨by ks p.park [], low.inv.of_abs_le (by ks p.park []), low, .const _⟩ }
  sharp _ e := by
    change Half.SharpThrough (a.gear t) (a.half e)
    rw [h.gear e, h.half]
    exact (h.ready_lead fees e).sharp
  tau := h.tau
  half := fun {v l} m => h.render (l := @l) m
  band {v l} _ := h.read_band v l

theorem refresh {j' w' b} (h' : Appears p j' w' b) (c : a.color = b.color) :
    a.Refresh b where
  port := h.port.trans h'.port.symm
  crop eq _ hi v := by
    rintro e l _ rfl
    refine ⟨?_, by rw [h.band, h'.band]⟩
    rw [h.half, h.hall] at hi
    have k : lead p b e = (lead p a e).cut b.crop := by
      simp only [lead, label, eq, c]
      rfl
    have m := h'.plays_lead e
    rw [k] at m
    rw [h.half, h'.half, k]
    exact (h.plays_lead e).tip m.toSetUp hi

theorem surveyed (ha : a.crop = .full) (v) : a.Surveyed v := by
  let b := { a with crop := Crop.lite }
  have m : Appears p j w b := ⟨h.toGala, h.role, h.acts⟩
  left
  refine ⟨fun e => ?_, by rw [h.band, m.band]⟩
  rw [h.half, m.half]
  simp only [lead]
  rw [ha]; rfl

omit h [Block] [Show] [Cast] [Fit] [PiecerAll] [Aperture]
  [Vista] [Bell] [AlmanacTables] [Desk] [Calendar] in
theorem side (e f) : (lead p a e).side f = lead p a f := by
  simp only [Player.side, lead, Ground.player, label_side]

theorem reprise [MatchAPI] : a.Reprise where
  spin u v t z can := by
    suffices ∀ e, ∃ D, (a.half e u).reprise (.az t z) (looped t z)
        a.ratio (a.band u) (a.band v) (a.half (xor e false) v) D by exact Classical.skolem.mp this
    intro e
    rw [Bool.xor_false, h.ratio e, h.band, h.half]
    obtain ⟨D, m, k⟩ := h.spin (label a e) a.crop t z can.1
    rw [label_south] at m
    have y := m.reprise k (p.park.ε 630)
    erw [side] at y
    exact ⟨D, y⟩
  rev u v can := by
    refine ⟨fun _ => 0, fun e => ?_⟩
    rw [Bool.xor_true, h.ratio e, h.band, h.half, h.half, ← side e (!e)]
    have m := h.rev (label a e) a.crop can.1
    rw [label_south] at m
    exact m.reprise (fun _ => Player.period_zero _) _

end Appears

variable [Rider]

theorem score_of_gala [GenericTheory] [IntegrationTheory] [D.Geo.MeridianTheory] [LensTheory]
    [ArcTheory] [ElemTheory] [ShootAPI] [MatchAPI]
    (run : ∀ {p : Ground} {j b w}, p.OK → Event p.toProvince j b w → Gala p j b w) :
    Role.rim.Score where
  live := by
    intro p hp s hs a r t ht
    have g : Gala (ground hp) s.i a.b s.w := by
      rw [ht.eq]; exact run hp hs
    apply Appears.solo ⟨g, r, ht.plays⟩
    have f := ht.fees
    rw [r] at f; exact f
  refresh := by
    rintro p hp a b r same ⟨act, j, w, e⟩ ⟨act', j', w', e'⟩
    have h : Appears (ground hp) j w a := ⟨run hp e, r, act⟩
    exact h.refresh ⟨run hp e', same.role.symm.trans r, act'⟩ same.color
  reprise := by
    rintro p hp a r ⟨act, j, w, e⟩
    have h : Appears (ground hp) j w a := ⟨run hp e, r, act⟩
    exact h.reprise

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
