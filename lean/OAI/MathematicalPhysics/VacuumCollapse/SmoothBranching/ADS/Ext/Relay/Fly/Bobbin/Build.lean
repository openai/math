module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Bobbin.Workshop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Satin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Finance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor.Axle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck

/-!
# Spindle providers

We put the pencils of `Workshop` into service. Glider pencils in the
A layer (ADS rgeo, roptic), through sharp calibration and the arc
protocol.

* `Panel.Strong` adds table guarantees including retimed unit Jacobian
  estimates and a longitudinal velocity lower bound. This is the
  remaining input for the calibration engine.
* `Lit`: installation check on a take at one fee schedule.
* `Order`: bundle the data for checking this in actual calls. We use
  `Roomy` throughout the check; even when not given a schedule we're
  guaranteed one that roomy.
* `ignite` passes this check; hence providers for `Shuttle` and
  `Running`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Bobbin

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option genSizeOf false
set_option genInjectivity false

section
open scoped KSolve
open Ultra Set ZoomCalc DSL Geod
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise T.Glide.Swift

open Stage Silo T.Glide Stave
open ZoomCalc.Cart (size)

attribute [local instance] spindle

/-!
## Panel passes calibration
-/

section

variable [Request] [Design] [Block] [Zoom]

namespace Panel

variable (a : Panel)

def Runs :=
  ∀ e v (z : Coord K), Base a.h z.1 → |z.2| ≤ 10 →
    a.h.d ^ s 604 ≤ |(a.p.unit a.h e (a.g v)).heading z 0|

structure Strong : Prop extends a.On where
  polish : a.p.Polish a.h a.dw a.m
  runs : a.Runs

abbrev shift (z z' : Coord K) := size (z - z') + |a.speed z - a.speed z'|
abbrev up (z : Coord K) := scaleTime a.h a.gain z
abbrev shot (e : Bool) (v : K) := (a.half e v).shot

variable {a} {c : K} {z z' : Coord K}

theorem Funded.fare (u : a.Funded) : Fly.fare a.dw ≤ a.B := by
  unfold Fly.fare; price [u.room, a.base.weight]

namespace Strong
variable [ArcTheory] [ElemTheory] (u : a.Strong)
include u

theorem valid (k : a.Active c z) (e v) :
    (a.scene e).Valid (a.pitch c) (a.roll v z) (a.shot e v) := by
  have j := u.strip k e v
  have b := j.there.base
  have t := j.there.time
  exact { j with
    toBook := u.book k e v
    time := u.runs _ _ _ b t.le
    bound := u.polish.jac _ (u.air _) u.fare b (by ksolve [t])
  }

variable [LensTheory]

theorem torque (k : a.Active c z) (e v) :
    ExactPrice (a.dw * s 606) ((a.shot e v).rate z) := by
  have h := (a.base.at_power (s 606)).mul (u.polish.torque (u.matched k e v))
  change ExactPrice _ ((a.shot e v).rate (a.roll v z).a)
  rw [(u.valid k e v).rate, Diagram.rate, mul_div_assoc]
  rwa [add_zero] at h

end Strong

open ZoomCalc.Cart ZoomCalc.BigZ
variable [GenericTheory]

theorem On.retime (u : a.On) (k : a.Active c z) :
    size (a.up z - a.up z') ≤ 10 * a.shift z z' := by
  refine size_prod_le ((size_fst_le (z - z')).trans ?_) ?_
  · ksolve [size_nonneg (z - z')]
  · change size (a.speed z * z.2 - a.speed z' * z'.2) ≤ _
    rw [size_k, ← sub_add_sub_cancel _ (a.speed z' * z.2), ← sub_mul, ← mul_sub]
    have v : |z.2 - z'.2| ≤ size (z - z') := by
      rw [← size_k]; exact size_snd_le (z - z')
    have g := u.gain (a.rise z'.1)
    ksolve [(u.early k).2, v, g.1, g.2]

namespace Strong
variable [ArcTheory] [ElemTheory] (u : a.Strong)
include u

theorem link (k : a.Active c z) (k' : a.Active c z') (e) {v v'}
    (h : Still a.h (a.g v) z.1) (h' : Still a.h (a.g v') z'.1) :
    (a.scene e).Link (a.shift z z') (a.pitch c) (a.roll v z) (a.roll v' z') (a.shot e v)
      (a.shot e v') := by
  have i := u.valid k e v
  have i' := u.valid k' e v'
  have l : size (z - z') ≤ a.shift z z' := le_add_of_nonneg_right (abs_nonneg _)
  have s₁ : |a.speed z - a.speed z'| ≤ a.shift z z' := le_add_of_nonneg_left (size_nonneg _)
  refine ⟨i, i', l, s₁, a.op.sharp (u.matched k e v) (u.matched k' e v') h h' l s₁, ?_⟩
  have j := u.polish.jac_diff e (a := a.up z) (a' := a.up z') (u.air v) (u.air v') u.fare u.fare
    i.there.base i'.there.base ((i.there.time.le).trans (by ksolve []))
    (i'.there.time.le.trans (by ksolve [])) h h'
  refine j.trans ?_
  change (a.h.d ^ s 603)⁻¹ * _ ≤ (a.h.d ^ s 604)⁻¹ * _
  ksolve (dial := a.base.dial) [u.retime (z' := z') k, size_nonneg (a.up z - a.up z')]

variable [IntegrationTheory] [LensTheory] [Geod.Theory]

theorem seat (k : a.Active c z) (e v) : (a.half e v).Seat a.G z := by
  have l : (a.scene e).due ≤ a.cost := by
    change a.dw * s 610 ≤ _
    price [a.base.weight]
  have j : (a.scene e).CanSeat a.G :=
    ⟨l.trans (by change _ ≤ a.B; price [u.room, a.cost_nn]), l.trans u.eta, l.trans u.cost⟩
  exact (u.valid k e v).seat j rfl rfl rfl rfl (u.sigma_low k.guard)

end Strong

end Panel
end

/-!
## Test for successful setup
-/

section

variable [Request] [Design] [Block] [Zoom]
variable [Forecast] [T.Ridge] [Loop] [Cap] [FlightTheory]

/-- Knotting a tag on a take. -/
def tag (a : Take) : Rig K :=
  ⟨a.b.hall, a.color, a.crop, spindleTable a, wheel a.b, a.tau,
    Weft.woven (cords a.b.print a.color)⟩

abbrev source (a : Take) : Hy (Rig ℝ) := realRig a.b.print a.crop a.color
abbrev stamp (a : Take) := zoomRig a.b.print a.crop a.color

theorem knit (a : Take) (k : stamp a = tag a) : spindleKnobs a = (tag a).knob :=
  (show spindleKnobs a = (stamp a).knob from rfl).trans (congrArg (fun r => r.knob) k)

structure Lamp (a : Take) where
  dw : ℝ
  base : Ground a.b.hall dw
  op : Operates a.b.hall dw (model a.color) (spindleTable a)

def light {a : Take} (h : Lamp a) (t : Toll) : Panel :=
  ⟨tag a, h.dw, h.base, h.op, a.b.nom, a.b.slip.dial, a.b.slip.dialPrices.Δ, spindleGear a t⟩

variable {a : Take} (h : Lamp a) (t : Toll)
local notation "L" => light h t

structure Lit : Prop where
  stamp : stamp a = tag a
  prints : (L).Printed (source a)
  strong : (L).Strong
  mesh (u) : (∀ i, Turn (u i)) → ∀ i, IntK (((L).thread.matrix *ᵥ u) i)
  paid : (L).thread.Paid (L).G.stitch (L).A

variable {h t}
namespace Lit
variable (u : Lit h t)
include u

theorem gain : spindleGain a = (L).gain :=
  congrArg (fun r => r.gain) u.stamp

theorem bare : spindleBare a = (L).half :=
  congrArg (fun r e v => r.bare e (a.b.nom v)) u.stamp

theorem knob : spindleKnobs a = (L).knob := knit a u.stamp

theorem active {c z} (k : Engaged a z c) : (L).Active c z := by
  have i := k.lap
  rw [u.gain] at i
  exact ⟨k.post, i⟩

variable [ArcTheory] [ElemTheory]

theorem cut : Cut a where
  shelves := u.strong.shelves
  phase := u.strong.phase
  periods := u.strong.periods
  gain := u.gain
  speed h hp := by rw [u.gain]; exact (u.strong.fabric_sharp h hp).fst
  range x := by rw [u.gain]; exact u.strong.gain x
  bare e v := by rw [u.bare]; rfl
  tau e v := by rw [u.bare]; rfl
  port e v := by rw [u.bare, u.knob]; rfl
  guide e v := by rw [u.bare, spindleGuide, u.gain]; rfl
  fringe e v := by rw [u.bare]; rfl
  q e v l := by rw [u.bare, u.knob]; rfl
  p e v l := by rw [u.bare, u.knob]; rfl
  knit e v l := by rw [u.bare, u.knob]; rfl
  fine e v := by rw [u.bare]; rfl
  mesh v := by rw [u.knob]; exact u.mesh v
  ride k e v := by
    rw [u.bare, u.gain]
    have h := u.active k
    exact (mem_nhdsZ.mp (u.strong.window h e v)).mem.trans
      (u.strong.valid h e v).shoots.pos

variable [Geod.Theory]

theorem opened : Opened a where
  tapes := u.prints.ink.toTapes
  gain := by rw [u.gain]; exact u.prints.gain_link
  bare k e := by rw [u.bare]; exact u.prints.render k.nom e

variable [GenericTheory] [LensTheory]

theorem protocol (e : Bool) {v : K → K} {z : Spark.Label} {c} (k : (L).Spin v c z) :
    Protocol (spindleGear a t) (fun r => (spindleBare a e (v r)).shot) z := by
  rw [u.bare]; exact u.strong.protocol k e

variable [IntegrationTheory]

theorem spins : Spins a t where
  width := by rw [u.gain]; exact u.prints.uniform_gain
  platform e := by rw [u.bare]; exact u.prints.platform _
  fit e v := by rw [u.bare]; exact u.strong.fit _ _
  grid e v l := by rw [u.bare]; exact u.paid.grid rfl _
  thread e v l := by rw [u.bare]; exact u.paid.thread (fun _ => rfl) (.inr fun _ => rfl) _ _
  seat e v _ _ k := by rw [u.bare]; exact u.strong.seat (u.active k) _ _
  atSeat e v _ _ k := by rw [u.bare]; exact u.strong.atSeat (u.active k) _ _

theorem dialed : Dialed a where
  clock e v _ _ k := by
    rw [u.bare]
    exact (u.strong.valid (u.active k) e v).resolution
  head e v _ _ k := by
    rw [u.bare, frequency, ray, u.gain]
    exact (u.strong.valid (u.active k) e v).velocity
  gradient e v _ _ k := by
    rw [u.bare, frequency, ray, u.gain]
    exact (u.strong.valid (u.active k) e v).error
  torque := by
    have i := (L).base.weight
    refine ⟨(L).dw * s 606, by price [i], ?_, ?_⟩
    · change _ ≤ (L).δ
      price [u.strong.δ, i]
    · intro e v _ _ k
      rw [u.bare]; exact u.strong.torque (u.active k) e v
  sharp e _ _ _ _ _ k k' i i' := by
    simp only [u.bare, frequency, u.gain]
    exact (u.strong.link (u.active k) (u.active k') e i i').tracks

end Lit

end

/-!
## Financing
-/

variable [Request] [Design] [Forecast] [Block]
  [T.Ridge] [Loop] [Cap] [FlightTheory]
  [Aperture] [Vista] [Bell]
  [Cinema]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

abbrev province (a : Take) (v : Cloth K) : Province := ⟨v, a.b.hall⟩

abbrev bill (a : Take) (i : ℤ) (w : ℝ) : Stagebill := ⟨i, a.b, w⟩

/-- Bundle stage guarantees for one take at one fee test. -/
structure Order where
  a : Take
  venue : Cloth K
  i : ℤ
  w : ℝ
  t : Toll
  role : a.role = .fly
  room : Roomy t i a.b.slip w a.crop Role.fly.rank
  event : Event (province a venue) i a.b w
  station : Station a.b.hall Calendar.dw FlightTheory.threshold
  small : a.b.hall.d ≤ 0.5
  pitch_zero : |a.b.hall.ann.p₀| ≤ a.b.hall.d⁻¹
  audit : Audit (bill a i w)
  depth : Depths (bill a i w)
  film : Filmstock (bill a i w)

namespace Order
variable (u : Order)

abbrev y := u.a.b.slip
abbrev B := u.t.charge / 10 ^ 75
abbrev p := pCut Calendar.dw u.y u.a.crop
abbrev δ := u.y.dialPrices.Δ

def lamp : Lamp u.a :=
  ⟨Calendar.dw, Ground.of_station u.station u.small, FlightTheory.operates u.station _⟩

abbrev panel := light u.lamp u.t

theorem cap : Capital u.y := u.audit.capital

theorem means : Means u.y u.w u.a.crop Role.fly.rank u.t :=
  u.audit.means (.inl u.room)

theorem depth_fee : 10000 * overhead Calendar.dw < u.δ := by
  price [u.cap.η, u.cap.Δ, Calendar.dw_nonneg]

theorem δ_pos : 0 < u.δ := by price [u.depth_fee, Calendar.dw_nonneg]

theorem nn : 0 ≤ u.p := (u.depth.cutoff _).2.2.1

theorem charge :
    10 ^ 95 * (u.p + Calendar.dw * s 650 + u.w + u.δ) < u.t.charge :=
  u.depth.bound u.room

theorem reserve :
    u.w ≤ u.B ∧ u.p ≤ u.B / 10 ^ 14 ∧ 100 * u.δ ≤ u.B / 10 ^ 14 := by
  price [u.charge, u.event.nonneg, Calendar.dw_nonneg, u.nn, u.δ_pos]

theorem pos : 0 < u.t.charge := by price [u.reserve.2.2, u.δ_pos]

theorem pitch :
    10 ^ 20 * u.B ≤ u.y.year.pen u.a.cell 20000 := by
  price [u.pos, u.means.upper, u.cap.pitch u.a.cell]

theorem stitch :
    10 ^ 20 * u.B ≤ u.y.year.pen u.a.cell 45000 := by
  price [u.pos, u.pitch, u.cap.stitch u.a.cell]

theorem η : overhead Calendar.dw ≤ u.t.η := by
  price [u.means.η, Calendar.dw_nonneg]

theorem cost : overhead Calendar.dw ≤ u.t.fee := by
  rw [u.means.fee.resolve_right (fun h => (by decide : ¬ 6 ≤ Role.fly.rank) h.1)]
  exact u.η

theorem cell : cell u.a.color = u.a.cell := by rw [Take.cell, u.role]

theorem stamp : stamp u.a = tag u.a := by
  rw [Bobbin.stamp, zoomRig, u.event.card, u.cell]; rfl

theorem fine : Price u.B u.a.ratio⁻¹ :=
  (u.cap.leaflet.ratio _).inv.price.mono (by price [u.cap.ratio u.a.cell, u.stitch, u.pos])

theorem funded : u.panel.Funded where
  δ := u.depth_fee
  bid := u.reserve.2.2
  aperture := ExactPrice.mon _
  pos := mon_pos _
  low := (u.depth.cutoff _).2.2.2.low.mono u.reserve.2.1
  cuts k := (u.depth.cutoff k).1
  tile := rfl
  pitch := u.pitch
  τ := u.cap.leaflet.knob _ _
  τ_pos := u.cap.leaflet.knob_pos _ _
  ratio := u.cap.leaflet.ratio_pos _
  fine := u.fine
  port := congrArg Knobs.port (knit _ u.stamp)
  cost := u.cost
  offset := u.cost
  eta := u.η

theorem fare : 100 * fare Calendar.dw ≤ u.B := by
  unfold Fly.fare; price [u.reserve.2.2, u.depth_fee, Calendar.dw_nonneg]

theorem air (v) : Air u.a.b.hall u.B (u.a.b.nom v) :=
  (u.film.reel _ u.fare u.reserve.1).toAir

theorem joint : UniformZ u.B (Function.uncurry u.a.b.nom) :=
  ⟨u.event.taut.width.lifts, fun x =>
    (u.event.taut.width.hol x).mono (disc_anti u.reserve.1)⟩

theorem near (v x) : Price 0 (u.a.b.nom v x - u.venue x) := by
  have d : 0 < u.a.b.hall.d := u.lamp.base.dial.1
  have e : u.a.b.hall.err ≤ 1 :=
    pow_le_one₀ d.le (by ksolve [u.small])
  intro i j
  have h := u.event.taut.drift 0 (by decide) (v, x) 0 (fun i => i.elim0) (fun i => i.elim0) i j
  rw [iterZ_zero] at h
  exact Price.one.of_abs_le <| (h.trans e).trans (le_abs_self _)

theorem drift (v v' x) : Price 0 (u.a.b.nom v x - u.a.b.nom v' x) := by
  simpa only [sub_sub_sub_cancel_right] using (u.near v x).sub (u.near v' x)

/-!
## Rendering the panel
-/

abbrev x : Hy Print := u.a.b.print
abbrev j := u.a.color

theorem link : u.a.b.hall.Link u.x.hall := u.event.edition.link

theorem reading : Reads u.y.dial u.x.year.dial := u.audit.dial

theorem leaflet : u.y.leaflet.Link u.x.year.leaflet :=
  u.event.edition.date.leaflet

theorem knob (n) : Reads (u.y.leaflet.knob u.a.cell n)
    (u.x.year.leaflet.knob (Bobbin.cell u.a.color) n) := by
  rw [u.cell]; exact u.leaflet.knob u.cap.leaflet _ _

theorem ratio : Reads u.a.ratio (u.x.year.leaflet.ratio (Bobbin.cell u.a.color)) := by
  rw [u.cell]; exact u.leaflet.ratio u.cap.leaflet _

theorem tau : Reads u.a.tau (wavelength u.x u.j) := u.knob 20000

theorem fine_step : Fine (Fly.fare Calendar.dw) (wavelength u.x u.j) :=
  ⟨_, _, u.tau, u.cap.leaflet.knob .., by price [u.pitch, u.pos],
   by price [u.fare, u.pitch, u.pos]⟩

theorem table :
    Table.Link u.a.b.hall (spindleTable u.a) (tableRaw u.x u.j) :=
  FlightTheory.link u.station u.link.d u.link.ann u.fine_step _

theorem fiber [Satin] : Table.FiberLink (spindleTable u.a) (tableRaw u.x u.j) :=
  Satin.fiberLink u.station u.link.d u.link.ann u.fine_step _

theorem axial : Reads ((spindleTable u.a).axial 0) ((tableRaw u.x u.j).axial 0) :=
  u.table.axial (mem_univ _) .zero

theorem Δ : Reads u.y.dial.Δ u.x.year.dial.Δ := u.reading.Δ

open OfScientific in
omit [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory]
  [Aperture] [Vista] [Bell] [AlmanacTables] [Desk] [Calendar] [Cinema] in
private theorem sci {m b e} : Reads (ofScientific m b e : K) (ofScientific m b e) := by
  have h := Reads.real (ofScientific m b e)
  erw [NNRatCast.toOfScientific_def, map_nnratCast] at h
  exact h

theorem endcut :
    Reads (Wheel.endcut u.a.b.hall u.y.dial)
      (u.x.hall.d ^ s 612 - 46.5 * u.x.year.dial.Δ) := by
  unfold Wheel.endcut tip
  exact (u.link.d.pow _).sub (sci.mul u.Δ)

theorem cutoff (k) :
    Reads (Wheel.cutoff u.a.b.hall u.y.dial k) (cutoffRaw u.x.hall u.x.year.dial k) := by
  unfold Wheel.cutoff cutoffRaw
  dsimp only
  apply Reads.max
  · exact sci.mul u.reading.a
  · cases k
    · exact Reads.zero
    · exact sci.mul u.reading.W
    · exact (u.link.d.pow _).div (.ofNat _) (by ksolve [])

theorem wheel :
    u.panel.w = Wheel.read u.a.b.hall u.y.dial (wheelRaw u.x) := by
  change zoomWheel u.a.b.print = _
  rw [zoomWheel, u.event.card, readDial_eq u.reading]

omit [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory]
  [Aperture] [Vista] [Bell] [AlmanacTables] [Desk] [Calendar] [Cinema] in
theorem taupe : Reads (2 * K.pi) (2 * Real.pi) :=
  (Reads.ofNat _).mul (Reads.real _)

theorem wheels :
    let a := u.panel
    a.w.Shelves a.h a.dial ∧
    a.w.ReadsInk a.j (source u.a).w ∧
    ∀ k, a.ink.Quantized (a.w.tape k) a.shade a.step a.snap a.μ (a.p.axial 0) a.ω := by
  dsimp only [Rig.ink]
  rw [u.wheel]
  apply Wheel.make u.funded.mesh_pos u.funded.mesh_tiny u.funded.cuts
    u.funded.step_pos u.funded.snap_pos
  · exact u.Δ.pow 6
  · exact u.cutoff
  · exact u.endcut
  · exact u.Δ.pow 4
  · exact u.tau.div taupe Panel.taupe_pos.ne'
  · exact (u.ratio.mul taupe).inv (mul_ne_zero u.funded.ratio.ne' Panel.taupe_pos.ne')
  · exact u.axial
  · exact Panel.slope_models u.link.ann

abbrev thread := knitting K.pi (u.y.leaflet.mesh u.a.cell)

theorem mesh_pos : 0 < u.thread.mesh := u.cap.leaflet.knob_pos _ _

theorem mesh_exact : ExactPrice u.panel.G.stitch u.thread.mesh :=
  u.cap.leaflet.knob ..

theorem cord : u.thread.Link (cords u.x u.j) :=
  ⟨(taupe.inv Panel.taupe_pos.ne').smul .one, .zero, u.knob 45000⟩

theorem thread_link : u.panel.thread.Link (source u.a).thread :=
  Weft.woven_link u.cord u.mesh_pos.ne'

theorem laces : Weft.Laces u.panel.thread u.thread :=
  Weft.woven_laces u.cord u.mesh_pos.ne'

theorem mesh (v) (h : ∀ i, Turn (v i)) (i) : IntK ((u.panel.thread.matrix *ᵥ v) i) := by
  rw [Weft.Pattern.matrix, u.laces.frame]
  rw [Matrix.smul_mulVec]
  apply u.laces.int.mul
  change IntK ((((2 * K.pi)⁻¹ • (1 : Matrix _ _ K)) *ᵥ v) i)
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
  exact h i

theorem paid : u.panel.thread.Paid u.panel.G.stitch u.panel.A := by
  refine u.laces.paid ?_ u.mesh_pos u.mesh_exact ?_ ?_
  · change 0 ≤ u.y.year.pen _ _; price [u.stitch, u.pos]
  · change Price _ ((2 * K.pi)⁻¹ • 1)
    zprice [Panel.taupe, u.funded.ask]
  · change Low _ ((2 * K.pi)⁻¹ • (1 : Matrix (Fin 3) _ K)).det
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    zprice [Panel.taupe, u.funded.ask]

theorem on : u.panel.On where
  toFunded := u.funded
  pitch_zero := u.pitch_zero
  air := u.air
  joint := u.joint
  drift := u.drift
  shelves := u.wheels.1
  quantized := u.wheels.2.2 _

variable [Satin]

theorem prints : u.panel.Printed (source u.a) where
  toOn := u.on
  hall := u.link
  q := u.fiber.q
  lead := u.fiber.lead
  table := u.table
  ink := u.wheels.2.1
  thread := u.thread_link
  wavelength := u.tau

theorem lit (runs : u.panel.Runs) : Lit u.lamp u.t :=
  ⟨u.stamp, u.prints, ⟨u.on, Satin.polish u.station _, runs⟩, u.mesh, u.paid⟩

end Order
end

/-!
## Providers
-/

section

variable [Rider]

variable [Armor.Axle]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

theorem Order.runs (u : Order) (h : (province u.a u.venue).OK) : u.panel.Runs := by
  intro e v z hz ht
  have q := (Armor.Axle.rolls h u.event.taut (u.air v) u.fare u.panel.m e hz ht).time
  refine q.trans ?_
  cases e
  · rw [Wing.sign, one_mul]; exact le_abs_self _
  · rw [Wing.sign, neg_one_mul]; exact neg_le_abs _

end

variable [Satin] [Margin] [Geod.RoundTheory] [T.Bridge.Outlook]
  [Province.Trust] [PiecerAll] [Cash] [Chest]

/-- Lighting a lamp for any eligible fee schedule. -/
theorem ignite [AlmanacTables] [Zoom] [Desk] [Calendar]
    {p : Province} {b : Stagebill} {a : Take} {t : Toll}
    (hp : p.OK) (hb : b.OK p) (ha : Loaded a b)
    (ht : Roomy t b.i a.b.slip b.w a.crop Role.fly.rank) :
    ∃ l : Lamp a, Lit l t := by
  rcases b with ⟨i, b, w⟩
  have eq : a.b = b := ha.stage
  subst b
  rcases p with ⟨v, h⟩
  have eq : a.b.hall = h := hb.hall
  subst h
  have k := hp.depot
  obtain ⟨_, e⟩ := k.echo
  have m := Chest.reserves hp
  have q : |a.b.hall.ann.p₀| ≤ a.b.hall.d⁻¹ :=
    e.slim.p₀.trans (by rw [← one_div]; exact (le_div_iff₀ k.d_pos).mpr k.cap)
  let u : Order :=
    ⟨a, v, i, w, t, ha.role, ht, hb, m.flight, k.d_small.trans (by ksolve []),
      q, Cash.audit hp hb, m.depths hb, m.film hb⟩
  exact ⟨u.lamp, u.lit (u.runs hp)⟩

variable [GenericTheory] [ArcTheory] [ElemTheory] [Geod.Theory] [LensTheory]

theorem running : Running := by
  constructor
  intro _ _ _ _ p s a hp hs ha t ht e v z c d l h r q k
  obtain ⟨_, u⟩ := ignite hp hs ha ht
  exact u.protocol e (c := c) ⟨h, r, q, fun t ht => u.active (k t ht)⟩

theorem shuttle [IntegrationTheory] : Shuttle := by
  constructor
  intro _ _ _ _ p s a hp hs ha
  have base := (Cash.audit hp hs).base a.crop Role.fly.rank
  rw [← ha.stage] at base
  obtain ⟨_, u⟩ := ignite hp hs ha base
  refine ⟨u.cut, u.opened, ?_, u.dialed⟩
  intro t ht
  obtain ⟨_, v⟩ := ignite hp hs ha ht
  exact v.spins

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Fly.Bobbin.shuttle
  SmoothBranching.ADS.Ext.Relay.Fly.Bobbin.running

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Bobbin
