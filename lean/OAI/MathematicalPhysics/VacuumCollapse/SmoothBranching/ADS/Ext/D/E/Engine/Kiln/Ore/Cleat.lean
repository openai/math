module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Glove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Window
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Authentic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Compass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.BandSlowFlip
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Slot recovery

Inside a single anchor window of the EH oscillator, on seats. F D3, D5,
D7–8 and D10 (here in particular for pilot channels).

* Read feedback using pins, obtaining the full window formulas
  (`Crook.Live.reply`), and a retained variant.
* Thus untrimmed feedback fulfills the hard tests by exact TT
  propagation (and the complementary tests hold also for
  trimmed feedback).
* For primary legs in released feedback, calibration through the
  **linearized equations** recovers the seed value with a price gain.
* Hinge calibration is exact.
* The coframe calibration means the readings at these windows are
  exactly bench readings at posed slots (`Crook.Same`, `Pose.Hooked`).
  For the density one must pay attention to the change of
  volume/orientation between entering with a measure (positive
  absolute Jacobian) and as a form (signed Jacobian).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Aurora
open scoped Matrix Classical

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
variable {b : Book} {o : Office b}

open Axis Ext.Raw Aurora.Raw
open scoped ArrayFast

/-- Equipment from the office design. -/
structure Gear [FrameTheory] (o : Office b) extends Ground o where
  venueL (a) : Lifts (o.oracle.venue a)
  auth : Authentic o.toJar o.vignette o.seed o.ehDock
  pins ⦃s : Show o.toJar⦄ : s.Valid → o.Pins s .warm
  splice {k} (ne : eh k ≠ 0) :
    o.rig.dock.horn.C k = o.ehDock.horn.C k ∧
    o.rig.dock.horn.T k = o.ehDock.horn.T k ∧
    ∀ r, o.rig.dock.buzz r k = o.ehDock.buzz r k

section
variable (o) (s : Show o.toJar) (l : Label b.page)

/-- Striped feedback signal. -/
structure Signal (r : Ret) (u y f : Packet b.page) : Prop where
  valid : s.Valid
  fee : (o.house s .warm).Feedback (o.rig.furnace r) u y f
  safe : r ≠ .full
  stripe : Stripe o s l y
  dye : Stripe o s l f

/-- Signal from a seed, at a released ticket. -/
structure Broadcast (k : Kick o.a) (y f : Packet b.page) : Prop where
  contract : s.Contract k
  send : ∃ r, ¬ Aurora.keep r l ∧ Signal o s l r (o.seed k) y f

/-- Signal at a retained ticket. -/
def Deposit (u y f : Packet b.page) :=
  ∃ r, Aurora.keep r l ∧ Signal o s l r u y f

end

/-- Window coefficients with this ticket, sky and clock. -/
structure Crook [FrameTheory] (o : Office b) where
  gear : Gear o
  c : o.a.Cell
  l : Label b.page
  v : K
  θ : K

namespace Crook

variable [FrameTheory] (p : Crook o)

abbrev sky := ![0, 0, p.v]
abbrev reel := p.gear.auth.camera
abbrev scene := p.reel.scene p.c p.l
abbrev w := p.reel.window p.c p.l
abbrev k := pack (p.l, 0)
abbrev pin := Engine.still p.sky p.θ p.l
abbrev Venue := o.oracle.venue p.sky

structure Live : Prop where
  anchor : ∃ job, Anchor o.toJar p.c job p.l.1

def HighSeat (x) := Fuzzy b.stepup (b.ann.level (p.w.chart x))

theorem pin_zero : p.pin 0 = 0 :=
  funext fun _ => congrFun (congrFun seat_zero _) _

theorem pin_add (u v) : p.pin (u+v) = p.pin u + p.pin v :=
  funext fun _ => congrFun (congrFun
    (seat_add (fun z => u z.1 z.2) (fun z => v z.1 z.2)) _) _

theorem pin_sub (u v) : p.pin (u-v) = p.pin u - p.pin v :=
  funext fun _ => congrFun (congrFun
    (seat_sub (fun z => u z.1 z.2) (fun z => v z.1 z.2)) _) _

theorem k_eh : eh p.k = p.l.1 := eh_enc ..

theorem k_stub : stub p.k = p.l := Prod.ext p.k_eh (gh_enc ..)

theorem k_int (hl : CartInt p.l) : CartInt p.k :=
  pack_reindex.cartInt_iff.mpr (cartInt_prod.mpr ⟨hl, .zero⟩)

theorem sec : p.w.secular = true ↔ p.l.1.Single := decide_eq_true_iff

theorem regular : Regular p.Venue where
  regular := ⟨_, p.gear.venueL _, fun x => (p.gear.valid.patch _ x).hol⟩
  symm x := (p.gear.valid.patch _ x).symm x mem_disc_self
  det x e :=
    let h : 0 < (-(p.Venue x).det).re := (p.gear.valid.patch _ x).pos
    (show False by simp [e] at h)

theorem taper {x} (hx : p.HighSeat x) : p.w.taper x = 1 :=
  (congrArg KC.ofK (p.gear.auth.valid.taper.one hx)).trans KC.ofK_one

namespace Live
variable {p} (h : p.Live)
include h

theorem ne : p.l.1 ≠ 0 :=
  let ⟨_, a⟩ := h.anchor; a.1

theorem mem : p.w ∈ o.ehDock.plan.windows p.k := by
  obtain ⟨job, a⟩ := h.anchor
  exact (p.gear.auth.calibrated.windows _ _).mpr
    ⟨p.c, job, p.k_eh.symm ▸ a, by rw [p.k_stub]⟩

theorem proper : p.reel.Proper o.vignette p.c p.l :=
  let ⟨_, a⟩ := h.anchor; p.gear.auth.valid.proper a

theorem ready : (plate o p.c).Ready p.scene := h.proper.ready

omit h in
theorem trust : Trust b p.Venue :=
  ⟨_, p.gear.valid.pos.le, fun X hx =>
    ⟨(p.gear.valid.patch _ _).hol,
     by rw [Venue, p.gear.venue _ hx, sub_self]; exact Price.zero⟩⟩

theorem fits : p.w.Fits o.oracle.Λ p.Venue :=
  p.gear.lam.symm ▸ p.gear.auth.proscenium.fits _ _ _ h.mem trust

variable [Pane.Factory]

theorem ticket : (plate o p.c).Ticket p.scene :=
  Pane.Factory.ticket (p.gear.toGround.ink _) h.ready

theorem good : p.w.Good := h.ticket.good

theorem bounds : ∃ c, p.w.Bounds c :=
  ⟨_, h.ticket.bounds (le_max_left _ _) (le_max_right _ _)⟩

end Live

variable {p} {s : Show o.toJar} {y f u : Packet b.page} {r : Ret}

abbrev cOp (p : Crook o) := o.ehDock.horn.C p.k
abbrev tOp (p : Crook o) := o.ehDock.horn.T p.k
abbrev buzz (p : Crook o) r := o.ehDock.buzz r p.k

namespace Live

variable (h : p.Live) (e : Signal o s p.l r u y f)
include h e

/-- Reading through a seat commutes with oscillator feedback. -/
theorem reply :
    let a := p.cOp (p.pin y)
    let d := p.tOp (p.pin f)
    p.pin y = p.pin u + (a - d) - (p.buzz r a - p.buzz r d) := by
  let C := fun a => (o.rig.dock.ops r).C (Clock.osc (y a))
  let T := fun a => (o.rig.dock.ops r).T (Clock.osc (f a))
  have eq : y = u+C-T := funext fun a => (e.fee.fixed _).trans (by
    change _ = u a + (o.rig.dock.ops r).C _ - _
    rw [Clock.osc_of_mean_zero (e.fee.wave.mean a)]
    rfl)
  have safe : r = .full → s.program.stage ≠ .late := fun hr => (e.safe hr).elim
  have pins := p.gear.pins e.valid
  obtain ⟨ce, te, be⟩ := p.gear.splice (p.k_eh.trans_ne h.ne)
  have pc : p.pin C = p.cOp (p.pin y) - p.buzz r (p.cOp (p.pin y)) := by
    rw [cOp, buzz, ← ce, ← be]
    exact pins.C _ safe e.fee.wave.has _ _ _ e.stripe.cart h.ne
  have pt : p.pin T = p.tOp (p.pin f) - p.buzz r (p.tOp (p.pin f)) := by
    rw [tOp, buzz, ← te, ← be]
    exact pins.T _ safe e.fee.has _ _ _ e.stripe.cart h.ne
  dsimp only
  refine (congrArg p.pin eq).trans ?_
  rw [pin_sub, pin_add, pc, pt, add_sub_assoc, sub_sub_sub_comm, ← add_sub_assoc]

end Live

variable [FourierTheory] [IntegrationTheory]

theorem pin_eq (hy : Stripe o s p.l y) :
    p.pin y = still p.sky p.θ y :=
  funext (hy.seat_eq _ _)

theorem smooth (hy : Stripe o s p.l y) : UniformZ o.wide (p.pin y) := by
  rw [pin_eq hy]
  exact hy.smooth ..

theorem symm (hy : Stripe o s p.l y) (x) : (p.pin y x).IsSymm := by
  rw [pin_eq hy]
  exact hy.symm ..

abbrev answer (p : Crook o) y f :=
  p.cOp (p.pin y) - p.tOp (p.pin f)

namespace Live
variable (h : p.Live) (e : Signal o s p.l r u y f)
include h e

theorem answers : p.w.Answers (p.pin y) (p.pin f) (p.answer y f) :=
  p.gear.auth.calibrated.answers (p.k_int e.stripe.cart) h.mem _ _
    (smooth e.stripe).lifts (smooth e.dye).lifts

omit [FourierTheory] [IntegrationTheory] in
theorem value {x} (hx : x ∈ p.w.S) :
    p.w.Y (p.pin y) x = p.w.Y (p.pin u) x +
      if Aurora.keep r p.l then p.w.rest (p.answer y f) x else p.w.Y (p.answer y f) x := by
  have bz m : p.w.Y (p.buzz r m) x =
      if Aurora.keep r p.l then p.w.render x (p.w.label m x) else 0 := by
    rw [← p.k_stub]
    exact p.gear.auth.calibrated.buzz (p.k_int e.stripe.cart) h.mem _ _ _ hx
  conv_lhs =>
    rw [h.reply e, p.w.lin_Y.map_sub, p.w.lin_Y.map_add]
  rw [Pi.sub_apply, Pi.add_apply, add_sub_assoc,
    p.w.lin_Y.map_sub (p.buzz _ _), Pi.sub_apply, bz, bz]
  split
  · rename_i k
    rw [Window.rest, ite_eq_left (p.sec.mpr k.1.1), answer, p.w.lin_label.map_sub,
      Pi.sub_apply, (p.w.lin_render _).map_sub]
  · rw [sub_zero, sub_zero]

variable [Pane.Factory]

theorem released (no : ¬ Aurora.keep r p.l) :
    p.w.Answers (p.pin y) (p.pin f) (p.pin y - p.pin u) := by
  have eq x (hx : x ∈ p.w.S) :
      p.w.Y (p.pin y - p.pin u) x = p.w.Y (p.answer y f) x := by
    rw [p.w.lin_Y.map_sub, Pi.sub_apply, h.value e hx, ite_eq_right no, add_sub_cancel_left]
  have a := h.answers e
  exact {
    virtual sec x hx := (eq x hx).trans (a.virtual sec x hx)
    plugged sec x hx rail := (eq x hx).trans (a.plugged sec x hx rail)
    along sec x hx r hr := by
      have g := h.good.rail sec x hx r hr
      exact (g.near.inter (a.along sec x hx r hr)).mono
        (fun _ h' => (eq _ (g.maps h'.1)).trans h'.2)
  }

end Live

/-- The readouts on a complementary solve. -/
structure Held (p : Crook o) (y f : Packet b.page) (x : K4) (z : SW.Lane KC) : Prop where
  slice : SW.Slice (p.w.v x) (p.w.Y (p.pin y) x)
  principal : p.w.principal (p.pin f) x = 0
  label : p.w.label (p.pin y) x = z

variable [Pane.Factory] [SW.Theory]

/-- At a retained slot, if paying TT (including zero). -/
theorem Live.held (h : p.Live) (d : Deposit o s p.l u y f)
    {x} (hx : x ∈ p.w.S) (ht : p.HighSeat x)
    {z} (e : p.w.Y (p.pin u) x = p.w.render x z) :
    p.Held y f x z := by
  obtain ⟨_, k, fg⟩ := d
  have sec := p.sec.mpr k.1.1
  have a := h.answers fg
  have b := h.value fg hx
  rw [ite_eq_left k, e, Window.rest_eq] at b
  have s : SW.Slice (p.w.v x) (p.w.Y (p.pin y) x) :=
    b.symm ▸ (h.good.render_tt hx sec z).slice.add
      (h.good.slice_project hx (h.good.answers_sliced a x hx))
  have y0 : p.w.rest (p.pin y) x = p.w.rest (p.answer y f) x := by
    rw [Window.rest_eq, b, (p.w.lin_project _).map_add, h.good.project_render hx sec,
      h.good.project_project hx, zero_add]
    rfl
  rw [h.good.answers_rest_of_slice a hx s, p.taper ht, one_smul] at y0
  exact ⟨s, by simpa using y0.symm, by
    rw [Window.label_eq, b, (p.w.lin_mark _).map_add, h.good.mark_render hx sec,
      h.good.mark_project hx sec, add_zero]⟩

variable {k : Kick o.a}
abbrev seed (p : Crook o) k := p.pin (o.seed k)

end Crook

namespace Broadcast
variable {s : Show o.toJar} {k : Kick o.a} {y f : Packet b.page} {l}
variable (t : Broadcast o s l k y f)
include t

theorem valid : s.Valid := let ⟨_, _, e⟩ := t.send; e.valid
theorem stripe : Stripe o s l y := let ⟨_, _, e⟩ := t.send; e.stripe
theorem dye : Stripe o s l f := let ⟨_, _, e⟩ := t.send; e.dye

end Broadcast
namespace Crook.Live
variable [FrameTheory] {p : Crook o} (h : p.Live)
variable {s : Show o.toJar} {y f : Packet b.page} {k : Kick o.a}
variable (t : Broadcast o s p.l k y f)
include h t

omit h in
theorem debut : p.reel.Debut o.vignette o.ehDock s k (o.seed k) :=
  p.gear.auth.debut t.valid t.contract

theorem plays : p.reel.Plays p.c p.l k p.sky p.θ (p.seed k) :=
  let ⟨_, a⟩ := h.anchor
  (debut t).play t.stripe.cart a _ _

variable [Pane.Factory]

theorem strummed {x} (hx : x ∈ p.w.S) :
    SW.Slice (p.w.v x) (p.w.Y (p.seed k) x) := by
  rw [(h.plays t).value hx]
  split
  · rename_i hr
    exact (h.good.render_tt hx (p.sec.mpr hr.1) _).slice.smul _
  · exact SW.slice_zero _

variable [FourierTheory] [IntegrationTheory]

theorem played : p.w.Answers (p.pin y) (p.pin f) (p.pin y - p.seed k) :=
  let ⟨_, no, e⟩ := t.send
  h.released e no

variable [Booster]

theorem sliced : p.w.Sliced (p.pin y) := by
  intro x hx
  have e := Booster.sliced h.good (h.played t) x hx
  rw [p.w.lin_Y.map_sub, Pi.sub_apply] at e
  simpa only [sub_add_cancel] using e.add (h.strummed t hx)

theorem tested {x} (hx : x ∈ p.w.S) (ht : p.HighSeat x) :
    p.w.tested (p.pin f) x = 0 :=
  Booster.tested_zero h.good (h.played t) (h.sliced t) (smooth t.dye).lifts
    (add_sub_cancel _ _).symm hx ((h.plays t).clear hx ht)

end Crook.Live

/-! ## The hinge itself -/

omit [Request] [Design] [Forecast] [Size] [Socket] in
theorem latch [SW.Theory] {w : Window}
    (h : w.Good) {y f a} (ay : w.Answers y f a) (slice : w.Sliced y)
    (sec : w.secular = true) {x r} (hx : x ∈ w.S) (hr : w.rail x = some r)
    (lo : r.left = r.now) (hi : r.right = r.now) :
    w.label a x = 0 := by
  have here := (h.rail sec x hx r hr).here
  have zero (f : K → SW.Lane KC) : integralZ (boxZ r.now r.now) f = 0 := by
    refine (integralZ_congr (g := fun _ => f r.now) ?_).trans ?_
    · rw [boxZ_set_k, Set.uIcc_self]; exact fun _ h => congrArg f h
    · rw [integralZ_const, boxZ_mass_k, sub_self, zero_smul]
  have avg (g) : r.average g = g r.now := by simp [Rail.average, lo, hi, sub_smul, zero]
  have tk (g) : r.take g r.now = 0 := by simp [Rail.take, lo, hi, zero]
  rw [Window.label_eq, h.answers_along ay hx sec hr, avg, tk, add_zero,
    here, Window.algebraic, Window.slice_eq (slice _ hx), (w.lin_mark _).map_smul,
    (w.lin_mark _).map_sub, (w.lin_mark _).map_sub, h.mark_render hx sec,
    h.mark_principal hx sec, sub_zero, Window.label_eq, sub_self, smul_zero]

namespace Crook.Live
variable [FrameTheory] [Pane.Factory] [Booster] [IntegrationTheory] [FourierTheory]
variable {p : Crook o} (h : p.Live)
variable {s : Show o.toJar} {y f : Packet b.page} {k : Kick o.a}
variable (t : Broadcast o s p.l k y f)
include h t

/-- On a leg with point hinge. -/
theorem hinge [SW.Theory] (rail : OnRail p.l)
    {n} (eq : p.l.1.point.node = n)
    (work : o.a.works p.c n.job)
    (kind : ¬ (n.kind = .cut ∨ n.kind = .star))
    {x} (hx : x ∈ p.w.S) (now : x 3 = o.a.s p.c n) :
    p.w.label (p.pin y) x = p.w.label (p.seed k) x := by
  subst n
  let r := p.reel.schedule.rail p.c p.l.1.point x
  have hr : p.w.rail x = some r := ite_eq_left rail
  obtain ⟨l, u, _⟩ := (p.gear.auth.valid.schedule.licensed _ work).spot kind
  have z := latch h.good (h.played t) (h.sliced t) (p.sec.mpr rail.1)
    hx hr (l.trans now.symm) (u.trans now.symm)
  rwa [p.w.lin_label.map_sub, Pi.sub_apply, sub_eq_zero] at z

end Crook.Live

/-! ## The secular model on the reading bench -/

namespace Crook

open Elastic Elastic.Taylor Elastic.Taylor.Oven

variable [FrameTheory] (p : Crook o)

abbrev bench := (plate o p.c).bench p.scene

/-- Agreement up to frequency normalization. -/
structure Same (x : K4) (t : Bench) : Prop where
  sec : p.w.secular = true
  g : t.g = (p.bench x).g
  q : t.q = (p.bench x).p
  ne : t.p 0 ≠ 0

omit [Request] [Design] [Forecast] [Size] [Socket] [FrameTheory] in
private theorem bench_agree {s t : Bench} (g : s.g = t.g) (q : s.q = t.q) :
    s.h = t.h ∧ s.u = t.u := by
  unfold Bench.h Bench.co Bench.normalize Bench.screen Bench.k Bench.u
  rw [g, q]
  exact ⟨rfl, rfl⟩

variable {p}

theorem Live.head (h : p.Live) (sec : p.w.secular = true) {x} (hx : x ∈ p.w.S) :
    (p.bench x).p 0 = 1 :=
  (h.ready.secular sec x (h.ready.sub hx)).2.1

theorem Live.same (h : p.Live) (sec : p.w.secular = true) {x} (hx : x ∈ p.w.S) :
    p.Same x (p.bench x) :=
  ⟨sec, rfl, by rw [Bench.q, h.head sec hx, inv_one, one_smul], (h.head sec hx).trans_ne one_ne_zero⟩

namespace Same
variable {t : Bench} {x} (s : p.Same x t)
include s

theorem qp : t.complexQ = p.w.p x := by rw [Bench.complexQ, s.q]; rfl

theorem v : p.w.v x = axis :=
  ite_eq_left s.sec

variable (h : p.Live) (hx : x ∈ p.w.S)
include h hx

theorem screen : t.h = p.w.h x :=
  (bench_agree s.g (s.q.trans (h.same s.sec hx).q.symm)).1.trans (ite_eq_left s.sec).symm

theorem render (z) : p.w.render x z = SW.writeTT t.h z := by
  rw [Window.render, s.screen h hx]
  exact one_smul ..

theorem u : t.complexU = p.w.u x :=
  congrArg Pane.cm ((bench_agree s.g (s.q.trans (h.same s.sec hx).q.symm)).2.trans
    (ite_eq_left s.sec).symm)

theorem read (M) : t.read M = p.w.mark x M := by
  rw [Bench.read, s.u h hx, s.screen h hx, Window.mark]
  rw [show p.w.amp x = 1 from rfl, inv_one, one_smul]

variable [Pane.Factory]

theorem straight : Pane.Straight t := by
  have patch := h.ready.sub hx
  obtain ⟨price, _, sq⟩ := h.ready.secular s.sec x patch
  constructor
  · rw [s.g]
    exact (p.gear.toGround.law p.c).symm patch
  · rw [s.g]
    exact ((p.gear.atlas.lit p.c).flat patch).high (by eprice [b.yr.pos])
  · exact s.ne
  · rw [s.q]; exact price
  · rw [s.g, s.q]
    have pos : 0 < p.w.target := by
      rw [Window.target, ite_eq_left s.sec, Window.slack]
      exact add_pos h.good.speed_pos (mul_pos (by norm_num) h.good.fee)
    exact sq.high pos

theorem rest {f} (hp : p.w.principal f x = 0) :
    t.rest (p.w.F f x) = 0 := by
  have m : (p.w.u x)⁻¹ = p.w.m x :=
    Matrix.inv_eq_left_inv (h.good.setup x hx).inv
  rw [Bench.rest, s.u h hx, s.qp, m, ← s.v]
  rw [Window.principal, ite_eq_left s.sec] at hp
  exact (smul_eq_zero.mp hp).resolve_left (mul_ne_zero
    (h.good.fine_exact hx).ne_zero
    (inv_ne_zero (mul_ne_zero (pow_ne_zero _ h.good.n) (h.good.vol x hx))))

end Same

variable [Pane.Factory]

theorem Live.render (h : p.Live) (sec : p.w.secular = true) {x} (hx : x ∈ p.w.S)
    {r z} (hz : Price r z) : Price r (p.w.render x z) := by
  have s := h.same sec hx
  have e := (Pane.Factory.bench (s.straight h hx)).h
  rw [s.render h hx]
  exact Price.sum (fun i _ => ((hz i).smul (e i)).mono (add_zero _).ge)

end Crook

/-! ## Price gain for a primary -/

/-- A broadcast for which the full density equation is just linearized. -/
structure Primary (o : Office b) (s : Show o.toJar) (l : Label b.page)
    (k : Kick o.a) (y f : Packet b.page) : Prop extends Broadcast o s l k y f where
  size : ∃ r, Price r y
  lin : f = libra o.rig y

namespace Crook.Live

variable [FrameTheory] {p : Crook o} (h : p.Live)
variable {s : Show o.toJar} {y f : Packet b.page} {k : Kick o.a}
include h

theorem soft (t : Broadcast o s p.l k y f) : p.w.SoftM (p.pin y) := by
  obtain ⟨_, a⟩ := h.anchor
  intro i j
  simp only [pin, Engine.still, seat_entry]
  exact (p.gear.auth.sensitive t.valid).soft (t.stripe.canvas i j) t.stripe.cart a _ _

theorem tracks (t : Broadcast o s p.l k y f) {r}
    (hy : p.w.Weight p.w.S r (p.pin y)) :
    p.w.Tracks p.w.S r (p.pin y) :=
  let ⟨_, a⟩ := h.anchor
  (p.gear.auth.sensitive t.valid).tracks _ t.stripe.canvas t.stripe.cart a _ _ r hy

variable [Pane.Factory]

theorem weight_seed (t : Broadcast o s p.l k y f) {r} (pk : Price r k) :
    p.w.Weight p.w.S r (p.seed k) where
  main x hx := by
    have z : Price 0 (p.w.taper x) := (p.gear.auth.valid.taper.price _).ofK
    rw [(h.plays t).value hx]
    split
    · rename_i rail
      refine (z.smul (h.render (p.sec.mpr rail.1) hx (r := r) ?_)).mono (zero_add _).ge
      exact ((Price.phase _).smul (pk _ _)).mono (zero_add _).ge
    · exact .zero
  rest sec x hx := by
    rw [Window.rest_eq, (h.plays t).value hx]
    split
    · rw [(p.w.lin_project x).map_smul, h.good.project_render hx sec, smul_zero]
      exact Price.zero
    · rw [(p.w.lin_project x).map_zero]; exact Price.zero

variable [FourierTheory] [IntegrationTheory] [Cal.ZoomTheory] [Booster]
variable (t : Primary o s p.l k y f)
include t

theorem improve {r} (hy : p.w.Weight p.w.S r (p.pin y)) :
    p.w.Weight p.w.S (r + p.w.fee) (p.pin y - p.seed k) := by
  have eq : p.pin f = Raw.L o.oracle.Λ p.Venue (p.pin y) := by
    rw [t.lin, pin_eq t.stripe]
    exact funext (t.stripe.libra_eq p.sky p.θ)
  exact Booster.contract h.good p.regular h.fits (Set.Subset.refl _) h.good.wide h.good.closed
    (eq ▸ h.played t.toBroadcast) (eq ▸ (smooth t.dye).lifts)
    (smooth t.stripe) (symm t.stripe)
    (h.soft t.toBroadcast) (h.sliced t.toBroadcast) hy (h.tracks t.toBroadcast hy)

theorem weight {r} (pk : Price r k) :
    p.w.Weight p.w.S r (p.pin y) := by
  refine bootstrap (fun d => p.w.Weight p.w.S d (p.pin y)) h.good.fee ?_ ?_
  · obtain ⟨d, price⟩ := t.size
    obtain ⟨c, bounds⟩ := h.bounds
    refine ⟨d - 100*c, Booster.weight_in h.good bounds (Set.Subset.refl _) ?_⟩
    rw [sub_add_cancel, pin_eq t.stripe]
    exact fun _ _ => price _ _
  · intro d hy
    have e := ((h.weight_seed t.toBroadcast pk).mono (min_le_left ..)).add
      ((h.improve t hy).mono (min_le_right ..))
    rwa [add_sub_cancel] at e

theorem gain (rail : OnRail p.l) {r} (pk : Price r k) {x} (hx : x ∈ p.w.S) :
    Price (r + b.i 13) (p.w.Y (p.pin y) x - p.w.Y (p.seed k) x) := by
  have fee : p.w.fee = b.i 32 := ite_eq_right fun h => h.2 rail
  have e := (h.improve t (h.weight t pk)).main x hx
  rw [p.w.lin_Y.map_sub, Pi.sub_apply, fee] at e
  exact e.mono (add_le_add le_rfl (by eprice [b.yr.pos]))

end Crook.Live

/-! ## Feeding pilot pieces -/

namespace Nugget

variable {s : Show o.toJar} {σ : Type} [Finite σ]
variable {p : Sample b.page σ} {w : σ → Label b.page}
variable (h : Nugget o s p w) (v : s.Valid)
include h v

theorem signal {I} (ne : I.Nonempty) {r u} (safe : r ≠ .full)
    (fee : (o.house s .warm).Feedback (o.rig.furnace r) u
      (p.grit o.rig I).y (p.grit o.rig I).F) :
    Signal o s (∑ i ∈ I, w i) r u (p.grit o.rig I).y (p.grit o.rig I).F :=
  ⟨v, fee, safe, (h.stripes ne).1, (h.stripes ne).2⟩

theorem combined (safe : p.t ≠ .full) {I} (hi : 2 ≤ I.card) :
    Signal o s (∑ i ∈ I, w i) p.t 0 (p.grit o.rig I).y (p.grit o.rig I).F :=
  let ne : I.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by decide) hi)
  h.signal v ne safe (h.fee _ _ ne (.inr ⟨hi, rfl⟩))

theorem one (safe : p.t ≠ .full) (i : σ) :
    Signal o s (w i) p.t (p.seed i) (p.grit o.rig {i}).y (p.grit o.rig {i}).F :=
  Finset.sum_singleton w i ▸ h.signal v (Finset.singleton_nonempty _) safe
    (h.fee _ _ (Finset.singleton_nonempty _) (.inl ⟨i, rfl, rfl⟩))

theorem primary [Forge.Smith] (valid : o.oracle.Valid)
    {i : σ} {k} (hk : s.Contract k) {r} (fee : Release o s p r i (o.seed k))
    (safe : r ≠ .full) (new : ¬ Aurora.keep r (w i)) :
    Primary o s (w i) k (p.grit o.rig {i}).y (p.grit o.rig {i}).F where
  contract := hk
  send :=
    ⟨r, new, Finset.sum_singleton w i ▸ h.signal v (Finset.singleton_nonempty _) safe fee.fee⟩
  size := (h.met (Finset.singleton_nonempty i)).size
  lin := h.singleton valid i

end Nugget

theorem Signal.cast_zero [FrameTheory] (g : Gear o) {s l r y f}
    (h : Signal o s l r 0 y f) (new : ¬ Aurora.keep r l) : Broadcast o s l 0 y f :=
  ⟨.zero, _, new, by rw [g.auth.linear.map_zero]; exact h⟩

/-! ## Passage to the pose -/

namespace Pose
open Elastic Elastic.Taylor Elastic.Taylor.Oven

variable [FrameTheory]

/-- At a live posed slot, reading this fee's window. -/
abbrev hook (a : Pose o) (g : Gear o) (t : Row b.page) (q : K4) : Crook o :=
  ⟨g, a.c, t.key, a.tv 1, (a.d q).2.1⟩

abbrev pixel (a : Pose o) (t : Row b.page) (q : K4) :=
  o.vignette.view (a.X q) t.key.1

structure Hooked (a : Pose o) (g : Gear o) (t : Row b.page) (q : K4) : Prop where
  visit : a.Visit q
  high : (a.hook g t q).HighSeat (a.r q)
  live : (a.hook g t q).Live
  seat : a.r q ∈ (a.hook g t q).w.S

variable {a : Pose o} {g : Gear o} {t : Row b.page} {q : K4}

theorem caught {s : Show o.toJar} (visit : a.Visit q)
    (high : Fuzzy b.stepup (b.ann.level (a.X q)))
    (hs : s.Sound) {job y}
    (e : s.Entry (a.d q) a.c job t.key.1 y) (ne : t.key.1 ≠ 0) :
    a.Hooked g t q where
  visit := visit
  high :=
    let eq := a.screen g.toGround visit.patch
    (show Fuzzy _ (b.ann.level (o.a.screen _ _)) from eq.symm ▸ high)
  live := ⟨job, ne, s, hs, _, _, e⟩
  seat := g.auth.valid.seats hs e ne (visit.point g.toGround)

/-- Pose metric output at this slot. -/
abbrev Y (a : Pose o) (t : Row b.page) (y) := a.take .metric t y
abbrev F (a : Pose o) (t : Row b.page) (f) := a.take .density t f

/-- Paid seed, in the Cartesian frame. -/
def Emits (a : Pose o) (t : Row b.page) (q : K4) (u : Packet b.page) (z : SW.Lane KC) : Prop :=
  KC.phase (-(t.phi q)) • u.seats (a.d q) t.key = (a.pixel t q).emit z

/-- Complementary readout. -/
structure Choked (M N : KM) (B : Bench) (z : SW.Lane KC) : Prop where
  slice : SW.Slice axis M
  rest : B.rest N = 0
  label : B.read M = z

namespace Hooked
local notation "p" => hook a g t q
local notation "x" => a.r q
variable (h : a.Hooked g t q)
include h

theorem chart : (p).w.chart x = a.X q := a.screen g.toGround h.visit.patch

theorem pin (y) :
    (p).pin y ((p).w.chart x) = Packet.seats y (a.d q) t.key :=
  congrArg _ h.chart

theorem pixel_eq (sec : (p).w.secular = true) :
    a.pixel t q = (p).w.pixel x := by
  rw [pixel, ← h.chart]
  exact h.live.proper.view ((p).sec.mp sec) h.seat

variable [Pane.Factory]

theorem jac :
    (p).w.jac x = (a.J q).map KC.ofK :=
  h.live.ticket.jac _

theorem det : ((p).w.jac x).det = (a.J q).det := by
  rw [h.jac]
  exact ((algebraMap K KC).map_det _).symm

theorem inv : ((p).w.jac x)⁻¹ = ((a.J q)⁻¹).map KC.ofK := by
  have d : (a.J q).det ≠ 0 :=
    (g.toGround.law a.c).det (r_patch g.toGround h.visit.patch)
  rw [h.jac]
  apply Matrix.inv_eq_right_inv
  change ((a.J q).map (algebraMap K KC)) * (((a.J q)⁻¹).map (algebraMap K KC)) = 1
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ d.isUnit, Matrix.map_one _ (map_zero _) (map_one _)]

abbrev twist (_ : a.Hooked g t q) :=
  KC.phase (-(t.phi q)) * (p).w.e x

omit [Pane.Factory] in
theorem price : Price 0 h.twist :=
  ((Price.phase _).mul (Price.phase _)).mono (zero_add _).ge

theorem ne : h.twist ≠ 0 := mul_ne_zero (KC.phase_ne_zero _) (h.live.good.e _ h.seat)

theorem metric (y) :
    a.Y t y q = h.twist • (p).w.Y ((p).pin y) x := by
  rw [Window.Y, twist, mul_smul, smul_inv_smul₀ (h.live.good.e _ h.seat),
    Window.metric, h.jac, h.pin]
  rfl

theorem density (f) :
    ∃ c : KC, a.F t f q = c • (p).w.F ((p).pin f) x := by
  let e := (p).w.e x
  let d := ((p).w.jac x).det
  refine ⟨KC.phase (-(t.phi q)) * (↑|(a.J q).det| * (e⁻¹*d)⁻¹), ?_⟩
  have hz : e⁻¹*d ≠ 0 :=
    mul_ne_zero (inv_ne_zero (h.live.good.e _ h.seat)) (h.live.good.jac_good _ h.seat)
  rw [Window.F, mul_smul, mul_smul, inv_smul_smul₀ hz, h.inv, h.pin]
  rfl

theorem enter (sec : (p).w.secular = true) {u z} (e : a.Emits t q u z) :
    a.Y t u q = (p).w.render x z := by
  rw [Y, a.take_strip, e, h.pixel_eq sec]
  have v := congrArg ((p).w.e x • ·) (h.live.good.enter_emit h.seat z)
  rw [Window.enter] at v
  rw [smul_inv_smul₀ (h.live.good.e _ h.seat), smul_inv_smul₀ (h.live.good.e _ h.seat)] at v
  refine Eq.trans ?_ v
  dsimp only [Axis.Pixel.Y, Window.pixel]
  rw [h.jac]
  rfl

variable {B : Bench}

theorem read (m : (p).Same x B) (y) :
    B.read (a.Y t y q) = h.twist • (p).w.label ((p).pin y) x := by
  rw [h.metric, m.read h.live h.seat, ((p).w.lin_mark x).map_smul, Window.label_eq]

theorem render_read (m : (p).Same x B) {u z} (e : a.Emits t q u z) :
    B.read (a.Y t u q) = z := by
  rw [h.enter m.sec e, m.read h.live h.seat, h.live.good.mark_render h.seat m.sec]

theorem enter' (sec : (p).w.secular = true) {u z} (e : a.Emits t q u z) :
    (p).w.Y ((p).pin u) x = (p).w.render x (h.twist⁻¹ • z) := by
  rw [((p).w.lin_render x).map_smul, ← h.enter sec e, h.metric, inv_smul_smul₀ h.ne]

theorem roundtrip (sec : (p).w.secular = true) (v) :
    (a.pixel t q).label ((a.pixel t q).emit v) = v := by
  rw [h.pixel_eq sec, h.live.good.label_emit h.seat sec]

theorem assess (m : (p).Same x B) (M) :
    assess (a.pixel t q) M = B.test (Form.density.toGlass o.a a.c (a.p q) M) := by
  rw [h.pixel_eq m.sec]
  funext i
  dsimp only [Kiln.assess, Window.pixel, Bench.test]
  rw [h.inv, h.det, m.screen h.live h.seat, KC.ofK_re]
  rfl

theorem label (m : (p).Same x B) (M) :
    (a.pixel t q).label M = B.read (Form.metric.toGlass o.a a.c (a.p q) M) := by
  rw [h.pixel_eq m.sec, m.read h.live h.seat]
  change (p).w.mark x (SmoothBranching.ADS.Ext.Axis.Pixel.Y _ M) = _
  dsimp only [Axis.Pixel.Y, Window.pixel]
  rw [h.jac]
  rfl

variable [FourierTheory] [IntegrationTheory]
variable {s : Show o.toJar} {k : Kick o.a} {y f u : Packet b.page} {z : SW.Lane KC}

theorem choked [SW.Theory] (m : (p).Same x B) (d : Deposit o s t.key u y f)
    (e : a.Emits t q u z) : Choked (a.Y t y q) (a.F t f q) B z := by
  have held := h.live.held d h.seat h.high (h.enter' m.sec e)
  exact {
    slice := by rw [← m.v, h.metric]; exact held.slice.smul _
    rest := by
      obtain ⟨_, eq⟩ := h.density f
      have r := m.rest h.live h.seat held.principal
      unfold Bench.rest at r ⊢
      rw [eq, (SW.lin_complement ..).map_smul, r, smul_zero]
    label := by rw [h.read m, held.label, smul_inv_smul₀ h.ne]
  }

theorem clogged [SW.Theory] (m : (p).Same x B) (d : Deposit o s t.key 0 y f) :
    Choked (a.Y t y q) (a.F t f q) B 0 := by
  apply h.choked m d
  rw [Emits, (Axis.Pixel.linear_emit _).map_zero]
  have e : Packet.seats (0 : Packet b.page) = 0 := seat_zero
  rw [e, Pi.zero_apply, Pi.zero_apply, smul_zero]

variable [Booster]

theorem sliced (d : Broadcast o s t.key k y f) :
    SW.Slice ((p).w.v x) (a.Y t y q) := by
  rw [h.metric]; exact (h.live.sliced d _ h.seat).smul _

theorem test (d : Broadcast o s t.key k y f) :
    SW.test ((p).w.p x) ((p).w.v x) (a.F t f q) = 0 := by
  have r := h.live.tested d h.seat h.high
  rw [Window.tested] at r
  obtain ⟨_, eq⟩ := h.density f
  rw [eq, (SW.lin_test ..).map_smul, r, smul_zero]

theorem hinge [SW.Theory] (m : (p).Same x B) (d : Broadcast o s t.key k y f)
    (rail : OnRail t.key) (e : a.Emits t q (o.seed k) z)
    (eq : t.key.1.point.node = a.n) (work : o.a.works a.c a.n.job)
    (kind : ¬ (a.n.kind = .cut ∨ a.n.kind = .star))
    (now : q 3 = o.a.s a.c a.n) :
    B.read (a.Y t y q) = z := by
  have time : a.r q 3 = q 3 := by
    obtain ⟨_, _, p₀⟩ := a.translate g.toGround
    rw [p₀ _ h.visit.patch]; exact add_zero _
  rw [h.read m, h.live.hinge d rail eq work kind h.seat (time.trans now)]
  exact (h.read m (o.seed k)).symm.trans (h.render_read m e)

theorem lead [Cal.ZoomTheory] (m : (p).Same x B) (d : Primary o s t.key k y f)
    (rail : OnRail t.key) (e : a.Emits t q (o.seed k) z)
    {r} (pk : Price r k) :
    Price (r + b.i 13) (a.Y t y q - SW.writeTT B.h z) := by
  rw [← m.render h.live h.seat, ← h.enter m.sec e, h.metric, h.metric, ← smul_sub]
  exact (h.price.smul (h.live.gain d rail pk h.seat)).mono (zero_add _).ge

end Hooked
end Pose

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore
