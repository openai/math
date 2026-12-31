module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Atlas.ElasticZealArrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Shield.Halo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoLocate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.VoucherCalder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnClasp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealLocketAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealSandwich
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealTagging
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Paying at an old ray

This supplies the packet bills for the old-ray case of the choke solution.

## Finding seats at the choke

At a ticket speaking on a single old ray, we can reconstruct:

* a session;
* the arm (over that ray);
* the fact that we are in the corresponding booth window.

The first two items are **unique** even under a looser test: session
printing the ticket with correct public cash, and the angle of the
point anywhere near the corresponding bearing. The looser test will
let us do internal data operations (liftable masking); we don't have
to find a witness or choose a branch as part of such an operation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
namespace Locket

open ZoomCalc Place Engine Engine.Aurora T.Glide
open scoped Engine.ArrayFast ZoomCalc.Tablet

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b}

/-- Target ray and transaction day. -/
structure Call (b : Book) where
  r : Ray b.page
  d : Date b.page
  later : r.node.date < d

namespace Call
variable (c : Call b)

abbrev age := Age.wage c.d.val true
abbrev date := c.d.val
abbrev width : ℝ := c.date + 0.2
abbrev pad := b.py c.width
abbrev pulse := b.pp c.width
abbrev showAt (j : Jar b) := c.age.showing j
abbrev child (i : Bool) := Node.kid c.r i c.d c.later

theorem pos : 0 < c.date := Nat.zero_le _ |>.trans_lt c.later

theorem le : c.date ≤ Rung.steps b.page := Nat.le_of_lt_succ c.d.isLt

theorem valid : c.age.Valid b := Age.wage_valid c.pos c.le _

theorem sound (hf : 0 < b.f) (j : Jar b) : (c.showAt j).Sound :=
  ⟨c.valid.program_sound hf _, c.valid.width_x hf, c.valid.width_time hf,
    fun hx => nomatch hx⟩

end Call

/-- The geometric setup. -/
structure Stage (j : Jar b) : Prop where
  pos : 0 < b.f
  ready : b.Ready
  venue : j.a.Venue
  view : j.a.View
  meter : j.a.Meter
  arena : j.Geometry
  admission {s : Show j} : s.Sound → s.Admission

namespace Call

variable (c : Call b) {a : Atlas b}

def label (s : Session a) : Ticket b.page :=
  Stem.word (a := a) (s.cell, c.r, s.parent)

def option (i : Bool) (s : Session a) : Prop :=
  s.Fits (c.child i) ∧ a.works s.cell c.r.node.job

abbrev bearing (i : Bool) (s : Session a) := a.bearing s.cell (c.child i)

structure Customer (d : SeatPoint) (l : Ticket b.page) (ζ : b.vault.set)
    (j : Jar b) : Prop where
  admits : (c.showAt j).Admits d l
  closed : ¬ (c.showAt j).Open d.2.2
  choke : Age.Choke j.a c.date d.2.2
  ne : l.1 ≠ 0
  single : l.1.Single
  ray : l.1.point = c.r
  pos : 0 < ζ.val.val
  cash : Price (-b.dayT c.width) (ζ.val.val * b.cashUnit)

structure Match (l : Ticket b.page) (ζ : b.vault.set) (i : Bool) (s : Session a) : Prop where
  cash : s.2.1 = ζ
  word : c.label s = l
  choice : c.option i s

structure Witness (d : SeatPoint) (l : Ticket b.page) (ζ : b.vault.set)
    (i : Bool) (s : Session j.a) (k : KV 4) : Prop extends c.Match l ζ i s where
  eligible : s.Eligible j.g (c.child i)
  angle : Price (b.d + c.pad) (k 3 - c.bearing i s)
  cart : b.ann.pocketChart k = d.2.2
  shutter : b.Shutter k
  window : k ∈ j.a.window s.cell
  wax : j.a.Wax s.cell (c.child i) c.width
    (j.a.booth s.cell c.r.node.job (j.beat d) (b.fly d.1 k) (d.1 2))

end Call

namespace Stage

variable {c : Call b} {d : SeatPoint} {l : Ticket b.page} {ζ : b.vault.set}
variable (h : Stage j)
include h

theorem speaks (hd : c.Customer d l ζ j) :
    ∃ (v : j.a.Cell) (x : Chit b.page K),
      Stem.word (a := j.a) (v, c.r, x) = l ∧ (c.showAt j).Speaks d (v, c.r, x) := by
  obtain ⟨v, job, y, e⟩ := hd.admits.entry hd.ne
  obtain ⟨rfl, code, sp⟩ := (h.admission (c.sound h.pos _)).grammar.single e hd.single
  rw [← hd.ray]
  refine ⟨v, l.1.phrase, Prod.ext code ?_, sp⟩
  have ee := sp.entry
  change (Stem.code (a := j.a) (v, l.1.point, l.1.phrase) = _) at code
  rw [code] at ee
  exact (hd.admits.copy hd.closed ee).symm

theorem trace {v : j.a.Cell} (ha : (c.showAt j).Active d v c.r.node.job) :
    ∃ k, b.ann.pocketChart k = d.2.2 ∧ b.Shutter k ∧ k ∈ j.a.window v ∧
      b.fly d.1 k = j.here v d ∧ j.a.cartDay d.2.2 = j.a.day (j.here v d) := by
  let k := j.a.pull v (b.eye d.2.2)
  have eye : b.Shutter (b.eye d.2.2) ∧ b.ann.pocketChart (b.eye d.2.2) = d.2.2 :=
    Classical.epsilon_spec ha.lit
  obtain ⟨orb, e⟩ := h.arena.atlas.pull (h.arena.aperture.shutter eye.1) v
  have chart := e.trans eye.2
  have lt : b.Lit d.2.2 := ha.lit
  rw [← chart] at lt
  have dep : j.here v d 2 = k 2 := add_zero _
  have ang : j.here v d 3 = k 3 := add_zero _
  exact ⟨k, chart, (h.arena.aperture.lit orb).mp lt,
    ⟨dep ▸ ha.slot.window.1, by rw [← ang]; exact ha.slot.window.2⟩, rfl,
    congrArg (j.a.toFieldData.day b)
      (((congrArg _ chart.symm).trans (h.arena.aperture.level orb)).trans dep.symm)⟩

/-- Translate a hit from pen coordinates based at here to the unrolling
used by the booth at the current pulse. -/
theorem price_intercept {v : j.a.Cell} {x : Chit b.page K}
    (hs : (c.showAt j).Speaks d (v, c.r, x)) :
    Price c.pad (j.a.intercept v c.r (j.a.unroll v c.r.node.job (j.beat d) (j.here v d))) := by
  obtain ⟨q, qp, here⟩ := h.arena.seating.center hs.active.lit hs.active.slot.window
  have seated := h.arena.seating.seated qp
  obtain ⟨t, z, slide⟩ := seated.pen_slide c.r.node.job
  have hit : Price c.pad (j.a.intercept v c.r ((j.a.lensAt v).back (j.here v d))) :=
    hs.hit.onRay
  rw [seated.intercept] at hit
  rw [Jar.pen, here] at slide
  rw [slide]
  change Price _ ((q 2 + 0) - _ * (q 3 + 0) - _)
  rw [add_zero, add_zero]
  exact hit

theorem sizes (c : Call b) :
    c.pad ∈ Set.Ioc 0 (0.2*b.d) ∧ c.pulse ≤ 0.2*b.d ∧ c.pad ≤ b.dayX c.width := by
  have r := c.valid.range
  obtain ⟨lo, hi⟩ := Book.py_range h.pos r
  refine ⟨⟨lt_of_lt_of_le ?_ lo, hi.trans ?_⟩,
    (Book.pp_range h.pos r).2.trans ?_, hi.trans (le_trans ?_ (Book.dayX_range h.pos r).1)⟩
  all_goals eprice [h.pos]

theorem approach {v : j.a.Cell} {x : Chit b.page K}
    (hd : c.Customer d l ζ j) (hs : (c.showAt j).Speaks d (v, c.r, x)) :
    ∃ i k, b.ann.pocketChart k = d.2.2 ∧ b.Shutter k ∧ k ∈ j.a.window v ∧
      j.a.Wax v (c.child i) c.width
        (j.a.booth v c.r.node.job (j.beat d) (b.fly d.1 k) (d.1 2)) ∧
      Price (b.d + c.pad) (k 3 - j.a.bearing v (c.child i)) := by
  obtain ⟨⟨lo, hi⟩, pulse, -⟩ := h.sizes c
  obtain ⟨k, chart, shutter, win, here, day⟩ := h.trace hs.active
  have link := h.meter.read c.r.node.job (j.beat d) hs.active.slot.window
  have cost : Price c.pad (j.a.day (j.here v d) - c.d.val) := day ▸ hd.choke.1
  have penDay := (link.day.mono hi).neg.add cost
  rw [neg_sub, sub_add_sub_cancel] at penDay
  have line := (h.venue.turf hs.active.slot.works).line (r := c.r) rfl
  obtain ⟨i, hit⟩ := line.choke c.d c.later link.patch lo (h.price_intercept hs) penDay
  refine ⟨i, k, chart, shutter, win, ?_, ?_⟩
  · rw [here, Atlas.wax_iff]
    refine ⟨?_, hit⟩
    rw [add_comm]
    exact (link.pulse pulse).mp hs.active.slot.pulse
  · have ang : j.here v d 3 = k 3 := by rw [← here]; exact add_zero _
    rw [← ang]
    exact h.venue.bearing_onNode hs.active.slot.window (by linarith only [lo, hi]) hit

theorem large : cost b (c.age.level b) < 8*b.i 2 := by
  unfold cost
  exact mul_lt_mul_of_pos_right (by linarith only [c.valid.level.2]) (by eprice [h.pos])

/-- Reconstruct a session from a ticket speaking for our ray. -/
theorem witness (hd : c.Customer d l ζ j) :
    ∃ i s k, c.Witness (j := j) d l ζ i s k := by
  obtain ⟨v, x, eq, hs⟩ := h.speaks hd
  obtain ⟨i, k, chart, shutter, win, wax, angle⟩ := h.approach hd hs
  let s : Session j.a := (v, ζ, fun e =>
    ⟨⟨x e, (hs.budget e).int⟩, mem_vault ((hs.budget e).price.high (by
      rw [neg_mul]
      exact neg_lt_neg (h.large (c := c))))⟩)
  have fits : s.Fits (c.child i) := by
    refine ⟨hd.pos, fun eq => (nomatch eq), ?_⟩
    intro r arm prev
    have : c.r = r := (Prod.mk.inj (Option.some.inj prev)).1
    subst r
    exact ⟨hs.ne, hs.visible⟩
  have works := hs.active.slot.works
  have booked : Age.book j.a v c.r.node.job := hs.active.slot.booked
  have older : c.r.node.job.date.val < c.date := lt_of_le_of_lt c.r.node.birth c.later
  exact ⟨i, s, k, ⟨rfl, eq, fits, works⟩,
    ⟨fits, works, (Age.book_older booked older).mono (le_add_of_nonneg_right (by norm_num)),
     booked, hs.budget, hd.cash⟩, angle, chart, shutter, win, wax⟩

variable {i i' : Bool} {s s' : Session j.a}

omit h in
theorem attends (m : c.Match l ζ i s) : l.1.AtRay c.r s.parent := by
  rw [← m.word]
  have ⟨ne, vis⟩ := m.choice.1.pair (r := c.r) (arm := i) rfl
  exact ⟨vis, ne, rfl⟩

/-- Match at nearby bearings is unique. -/
theorem unique [Wire] (hd : c.Customer d l ζ j) (m : c.Match l ζ i s)
    (m' : c.Match l ζ i' s') {t : K} (turn : Turn t)
    (high : High b.d (c.bearing i s - (c.bearing i' s' + b.ann.a*t))) :
    i = i' ∧ s = s' := by
  have label := congrArg Prod.fst (m.word.trans m'.word.symm)
  have ne : (c.label s).1 ≠ 0 := by rw [m.word]; exact hd.ne
  have lane : j.a.lane s.cell c.r.node.job = j.a.lane s'.cell c.r.node.job :=
    wire_lane label ne
  obtain ⟨same, -, eq⟩ := h.venue.bearing_unique h.ready.regular.a
    m.choice.2 m'.choice.2 lane c.later turn high
  exact ⟨eq, Session.ext same
    (congrArg (fun z : b.vault.set => z.val.val) (m.cash.trans m'.cash.symm))
    ((Wire.law.unique_ray (attends m)).2.symm.trans (Wire.law.unique_ray (attends m')).2)⟩

theorem thru {D : K → SeatPoint}
    (hp : (c.showAt j).ZoomPose (c.showAt j).day D)
    {t : K} (ht : t ∈ delta) (hd : c.Customer (D t) l ζ j) :
    ∃ p : K → KV 4, Arc p ∧ (∀ u ∈ delta, b.Shutter (p u)) ∧
      (∀ u ∈ delta, b.ann.pocketChart (p u) = (D u).2.2) ∧
      (∀ u ∈ delta, High (b.d + c.pad) (p u 3 - p 0 3)) := by
  have s := c.sound h.pos j
  have x := And.intro s.x.1 (s.x.2.trans (show b.band ≤ 0.2*b.d by eprice [h.pos]))
  have mod : (c.showAt j).widths.Moderate b (c.showAt j).x := by
    refine ⟨⟨le_trans ?_ x.1,x.2⟩, ⟨le_trans ?_ s.time.1, s.time.2.trans ?_⟩, x⟩
    all_goals eprice [h.pos]
  obtain ⟨v, _, -, sp⟩ := h.speaks hd
  obtain ⟨_, qp, -⟩ := h.arena.seating.center sp.active.lit sp.active.slot.window
  obtain ⟨_, q, -⟩ := h.arena.weather.pose mod hp ht qp
    (sp.active.slot.pulse.high (lt_of_lt_of_le (by eprice [h.pos]) s.program.pulse.1))
  exact ⟨_, q.probe.arc, fun _ hu => (q.point hu).stalls.2, fun _ hu => (q.point hu).screen,
    fun _ hu => (q.probe.move hu 3).mono (add_le_add le_rfl (h.sizes c).2.2)⟩

/-! ## Internal addressing -/

variable (c i s)

theorem int_label [Wire] : CartInt (c.label s) := by
  have digits : CartInt (c.r.put s.parent) := (Wire.law.int_slate _).mpr <| by
    intro r d
    rw [Ray.put_apply]
    split
    · rw [Ray.cap_at]
      split
      · exact s.int_parent d
      · exact IntK.zero
    · exact IntK.zero
  exact cartInt_prod.mpr
    ⟨Wire.law.int_wire (h.venue.int _ _) digits, Wire.law.int_copy digits⟩

theorem lifts_option : Lifts (c.option (a := j.a) i) :=
  (SealedZ.lifts_fits _).and <| (h.venue.read.works.apply _).comp
    (Session.lifts_cell .id) (Set.mapsTo_univ ..)

theorem lifts_bearing : Lifts (c.bearing (a := j.a) i) :=
  (h.venue.bearing_lifts h.view.β _).comp (Session.lifts_cell .id) (Set.mapsTo_univ ..)

theorem lifts_label : Lifts (c.label (a := j.a)) := by
  have lane : Lifts (fun s : Session j.a => j.a.lane s.cell c.r.node.job) :=
    (h.venue.read.lane.apply _).comp (Session.lifts_cell .id) (Set.mapsTo_univ ..)
  let put : Chit b.page K →ₗ[K] Slate b.page K :=
    { c.r.put with map_smul' := c.r.put_smul }
  have pay := (Session.lifts_parent (a := j.a) (U := Set.univ) .id).linear put
  have y := pay.linear rect
  exact (y.pair (lane.smul y)).pair (pay.linear Slate.copy)

end Stage

/-! ## Angular mask -/

variable {a : Atlas b}

namespace Call
variable (c : Call b) (i : Bool) (s : Session a)

open scoped Classical in
/-- Mask by option and angle. -/
def mark (X : K4) : KC :=
  if c.option i s then (Shield.halo b (c.pad/2) (c.bearing i s) X : KC) else 0

theorem mark_price (X : K4) : Price 0 (c.mark i s X) := by
  unfold mark
  split
  · exact (Price.one.of_le (Shield.halo.range ..).1 (Shield.halo.range ..).2).ofK
  · exact .zero

end Call

namespace Stage

open Shield
variable (h : Stage j) (c : Call b) (i : Bool) (s : Session j.a)
include h

theorem mark_lifts [Geo.Locate] :
    Lifts (Function.uncurry (c.mark (a := j.a) i)) := by
  classical
  refine ((h.lifts_option c i).comp LiftsOn.id.fst (Set.mapsTo_univ ..)).if_then_else ?_ (.const _)
  exact ((halo.lifts h.ready.regular _).comp
    (((h.lifts_bearing c i).comp LiftsOn.id.fst (Set.mapsTo_univ ..)).pair LiftsOn.id.snd)
    (Set.mapsTo_univ ..)).ofK

theorem move {v v' φ} (e : Dance b v v' φ) (X : K4) :
    c.mark i s (φ.pos X) = c.mark i s X := by
  rcases e with (_|_)
  · subst φ; rw [Rotate.Iso.pos_ident]
  subst φ
  rw [Sky.turn, Rotate.Iso.pos_az_eq]
  unfold Call.mark
  split
  · exact congrArg KC.ofK (halo.move h.ready.regular ..)
  · rfl

theorem room : b.w < b.d := by rw [h.ready.width, Book.fare]; eprice [h.pos]

variable {c} {d : SeatPoint} {l : Ticket b.page} {ζ : b.vault.set}

theorem arc [ElemTheory] {D : K → SeatPoint}
    (hp : (c.showAt j).ZoomPose (c.showAt j).day D)
    {t : K} (ht : t ∈ delta) (hd : c.Customer (D t) l ζ j) :
    Arc (fun t => c.mark i s (D t).2.2) := by
  obtain ⟨p, pa, pd, chart, mv⟩ := h.thru hp ht hd
  have r := (h.sizes c).1.1
  unfold Call.mark
  split
  · refine (halo.arc h.ready.regular h.room (half_pos r).le pa pd ?_ (c.bearing i s)).ofK.congr ?_
    · exact fun u hu => (mv u hu).mono (by linarith only [r])
    · intro u hu; simp only [chart u hu]
  · exact .const _

variable {i s} {k : KV 4}

theorem one (w : c.Witness (j := j) d l ζ i s k) : c.mark i s d.2.2 = 1 := by
  have turn : Turn 0 := by rw [Turn, zero_div]; exact IntK.zero
  rw [← w.cart, Call.mark, ite_eq_left w.choice,
    halo.one h.ready.regular h.room w.shutter turn, KC.ofK_one]
  rw [mul_zero, add_zero]
  exact w.angle.high (by linarith only [(h.sizes c).1.1])

/-- Any session at this cash printing the ticket, if the mask is
nonzero, must be the witness session at the witness arm. -/
theorem sole [Wire] (hd : c.Customer d l ζ j) (w : c.Witness (j := j) d l ζ i s k)
    {i' : Bool} {s' : Session j.a} (cash : s'.2.1 = ζ) (word : c.label s' = l)
    (mark : c.mark i' s' d.2.2 ≠ 0) :
    i = i' ∧ s = s' := by
  rw [← w.cart, Call.mark] at mark
  split at mark
  case isFalse => contradiction
  have ne : halo b (c.pad/2) (c.bearing i' s') (b.ann.pocketChart k) ≠ 0 := by
    intro e
    rw [e, KC.ofK_zero] at mark
    contradiction
  obtain ⟨_, turn, near⟩ := halo.support h.ready.regular h.room w.shutter ne
  refine h.unique hd w.toMatch ⟨cash, word, ‹_›⟩ turn ?_
  have r := (h.sizes c).1.1
  have far := (w.angle.high (lt_add_of_pos_right b.d r)).neg.add
    (near.high (lt_add_of_pos_right b.d (half_pos r)))
  rwa [neg_sub, sub_add_sub_cancel] at far

end Stage

/-! ## Making payments -/

open Engine.Kiln

variable [E.Size] [Place.Socket]
variable (o : Office b) (c : Call b) (f : Packet b.page)

/-- The single-ray debt and background laws in force at it. -/
structure Desk : Prop where
  stage : Stage o.toJar
  wide : 0 ≤ o.wide
  latch : Latch o c.age
  bill : Bill o c.date f
  ray : keep (.singleton c.r) f = f

abbrev part (s : Session o.a) :=
  pick (c.label s) (cents o f s.2.1)

/-- The payment for a session: the right offset and label, masked by
the geometric conditions. -/
def payment (i : Bool) (s : Session o.a) : Packet b.page :=
  fun a z => c.mark i s z.2 • part o c f s a z

namespace Desk

variable {o c f}
variable {d : SeatPoint} {l : Ticket b.page}

theorem admits {g : Packet b.page} (hg : Cabin o c.age g)
    (hl : CartInt l) (ne : g.seats d l ≠ 0) :
    (c.showAt o.toJar).Admits d l := by
  by_contra h
  refine ne (Matrix.ext fun i j => ?_)
  rw [Packet.seats, seat_entry]
  exact not_ne_iff.mp (fun h' => h (((hg.has i j).1.carries hl h')))

theorem source (ne : f.seats d l ≠ 0) : ∃ w, f d.1 (w, d.2.2) ≠ 0 := by
  by_contra! h
  apply ne
  simp only [Packet.seats, seat, h, fourierCoeffZ_zero]

omit [E.Size] [Place.Socket] in
theorem decode {e : Place.Code b.page K} {r : Ray b.page} (he : channel e = .ray r) :
    e ≠ 0 ∧ e.Single ∧ e.point = r := by
  unfold channel at he
  split_ifs at he with ne sig
  exact ⟨ne, sig, by cases he; rfl⟩

variable (h : Desk o c f) (ζ : b.vault.set)
include h

theorem base : Cabin o c.age f := h.bill.cabin

theorem cabin_cents : Cabin o c.age (cents o f ζ) := by
  rw [cents]
  split
  · exact (h.latch.tone_law ζ.val.2).closed h.base
  · exact h.latch.zero

theorem habitat {a z} (nz : f a z ≠ 0) {X} (hx : z.2 = X) :
    ¬(c.showAt o.toJar).Open X ∧ Age.Choke o.a c.date X := by
  have obs := And.intro (h.base.vault nz) (h.bill.supp nz)
  rw [hx] at obs
  exact ⟨fun op => op.elim (fun e => e h.latch.late) obs.1.2, obs.2⟩

theorem customer (hl : CartInt l) (ne : (cents o f ζ).seats d l ≠ 0) :
    c.Customer d l ζ o.toJar := by
  have adm := admits (h.cabin_cents ζ) hl ne
  have hz : IntK ζ.val.val := ζ.val.2
  rw [cents] at ne
  split at ne
  case isFalse => rw [seats_zero] at ne; exact False.elim (ne rfl)
  rename_i pos
  obtain ⟨_, here⟩ := source ne
  obtain ⟨_, _, there⟩ := (h.latch.tone_law hz).origin h.base here
  have cash := h.latch.tone_bound h.base h.bill.host hz (fun e => here (by rw [e]; rfl))
  have eq := (h.latch.tone_keep h.base (.singleton c.r) hz).symm
  rw [h.ray] at eq
  have channel_eq : channel l.1 = .ray c.r :=
    (h.latch.keep_eq ((h.latch.tone_law hz).closed h.base) _).mp eq d l hl ne
  obtain ⟨nonzero, single, point⟩ := decode channel_eq
  obtain ⟨cl, choke⟩ := h.habitat there (X := d.2.2) rfl
  exact ⟨adm, cl, choke, nonzero, single, point, pos, cash⟩

theorem tt_cents : tt o (cents o f ζ) = cents o f ζ := by
  rw [cents]
  split
  · rw [h.latch.tt_tone h.base ζ.val.2, h.bill.tt]
  · exact tt_zero o

theorem pure_cents : PureTone o (cents o f ζ) ζ.val.val := by
  rw [cents]
  split
  · exact h.latch.pure_tone h.base ζ.val.2
  · exact PureTone.zero

theorem price_cents {q : ℝ} (p : Price q f) : Price (q - handle o) (cents o f ζ) := by
  rw [cents]
  split
  · exact (h.latch.tone_law ζ.val.2).price h.base p
  · exact .zero

variable (i : Bool) (s : Session o.a)

theorem cabin_part : Cabin o c.age (part o c f s) :=
  (h.latch.pick_law _).closed (h.cabin_cents _)

open scoped Classical in
theorem seats (hl : CartInt l) :
    (part o c f s).seats d l = if l = c.label s then (cents o f s.2.1).seats d l else 0 :=
  h.latch.out_pick (h.cabin_cents _) _ _ hl

theorem source_part (hl : CartInt l) (ne : (part o c f s).seats d l ≠ 0) :
    l = c.label s ∧ (cents o f s.2.1).seats d l ≠ 0 := by
  rw [h.seats s hl] at ne
  split at ne
  · exact ⟨‹_›, ne⟩
  · contradiction

theorem cabin [Geo.Locate] [ElemTheory] : Cabin o c.age (payment o c f i s) := by
  refine h.latch.mask (h.cabin_part s) ⟨?_, ?_, ?_⟩
  · exact (h.stage.mark_lifts c i).comp ((LiftsOn.const s).pair .id) (Set.mapsTo_univ ..)
  · intro _ _ _ e _ _ _ _ _
    exact h.stage.move c i s e _
  · intro v ξ p hp _ ht _ hl ne
    have hd := h.customer _ hl (h.source_part s hl ne).2
    exact h.stage.arc i s (Show.zoomPose_day _ hp) ht hd

theorem tt_payment : tt o (payment o c f i s) = payment o c f i s := by
  unfold payment part
  rw [tt_mask, h.latch.tt_pick (h.cabin_cents _), h.tt_cents]

theorem tone : PureTone o (payment o c f i s) s.cash :=
  PureTone.mask (h.latch.pure_pick (h.cabin_cents _) (h.pure_cents _) _) _

theorem price {q : ℝ} (p : Price q f) :
    Price (q - 100000000 * o.wide) (payment o c f i) := by
  intro s a z
  have hp : Price (q - handle o - handle o) (part o c f s) :=
    (h.latch.pick_law _).price (h.cabin_cents _) (h.price_cents _ p)
  exact ((c.mark_price i s _).smul (hp a z)).mono (by unfold handle; linarith only [h.wide])

theorem lift [Geo.Locate] [Wire] : LiftsPacket (payment o c f i) := by
  have part_lift : LiftsPacket (part o c f) :=
    h.latch.lift_pick (fun s => h.stage.int_label c s) (h.stage.lifts_label c)
      (fun s => h.cabin_cents s.2.1)
      ((h.latch.cents_lift h.base).comp (LiftsOn.id.fst.snd.fst.pair LiftsOn.id.snd)
        (Set.mapsTo_univ ..))
  exact ((h.stage.mark_lifts c i).comp (LiftsOn.id.fst.pair LiftsOn.id.snd.snd.snd)
    (Set.mapsTo_univ ..)).smul part_lift

theorem paid (hl : CartInt l) (ne : (payment o c f i s).seats d l ≠ 0) :
    l = c.label s ∧ c.mark i s d.2.2 ≠ 0 ∧ (cents o f s.2.1).seats d l ≠ 0 := by
  unfold payment at ne
  rw [seats_mask] at ne
  obtain ⟨eq, nz⟩ := h.source_part s hl
    (d := d) (fun he => ne (by rw [he, smul_zero]))
  exact ⟨eq, fun he => ne (by rw [he, zero_smul]), nz⟩

variable [Wire]

theorem reach (hl : CartInt l) (ne : (payment o c f i s).seats d l ≠ 0) :
    l = c.label s ∧ (s.pod (h := o.toJar) (c.child i)).Reaches d ∧
      s.Eligible o.g (c.child i) := by
  obtain ⟨eq, mark, nz⟩ := h.paid i s hl ne
  have hd := h.customer _ hl nz
  obtain ⟨_, _, _, w⟩ := h.stage.witness hd
  obtain ⟨rfl, rfl⟩ := h.stage.sole hd w rfl eq.symm mark
  exact ⟨eq, ⟨_, _, rfl, w.cart, w.window, w.wax⟩, w.eligible⟩

variable [Geo.Locate] [ElemTheory]

theorem packs :
    Packs o (s.pod (c.child i)) (c.label s) (payment o c f i s) := by
  refine ⟨h.cabin i s, h.tt_payment i s, h.tone i s, ?_⟩
  intro _ _ hl ne
  obtain ⟨eq, hit, _⟩ := h.reach i s hl ne
  exact ⟨eq, hit⟩

theorem eligible (ne : payment o c f i s ≠ 0) : s.Eligible o.g (c.child i) := by
  by_contra bad
  refine ne (h.latch.ext (h.cabin i s) h.latch.zero fun d l hl => ?_)
  rw [seats_zero]
  exact not_ne_iff.mp (fun nz => bad (h.reach i s hl nz).2.2)

/-! ## Paying in full

At each seat we can regroup by the cash coordinate. If there's a
nonzero cent, it is paid exactly by the witness. -/

variable [GenericTheory]
open scoped Classical

omit [ElemTheory] in
theorem lifts_seat [IntegrationTheory] (d : SeatPoint) (l : Ticket b.page) :
    Lifts (fun s => (payment o c f i s).seats d l) := by
  simp only [Packet.seats, seat, fourierCoeffZ_apply]
  refine LiftsOn.integralZ_finite ?_
  exact (((LiftsOn.const (-l)).pairZ LiftsOn.id.snd).wave).smul
    ((h.lift i).comp (LiftsOn.id.fst.pair ((LiftsOn.const d.1).pair
      ((liftsOn_enc LiftsOn.id.snd.fst LiftsOn.id.snd.snd
        (.const d.2.1)).pair (.const d.2.2)))) (Set.mapsTo_univ ..))

omit [Geo.Locate] [ElemTheory] in
theorem fiber (hl : CartInt l) :
    ∑ i : Bool, (∫ᶻ s : Session o.a,
      if s.2.1 = ζ then (payment o c f i s).seats d l else 0 ∂tabZ _) =
    (cents o f ζ).seats d l := by
  let amount (i : Bool) (s : Session o.a) :=
    if s.2.1 = ζ then (payment o c f i s).seats d l else 0
  have src {i s} (ne : amount i s ≠ 0) :
      s.2.1 = ζ ∧ l = c.label s ∧ c.mark i s d.2.2 ≠ 0 ∧
        (cents o f ζ).seats d l ≠ 0 := by
    dsimp [amount] at ne
    split at ne
    · rename_i e
      rw [← e]
      exact ⟨rfl, h.paid _ _ hl ne⟩
    · contradiction
  change ∑ i, (∫ᶻ s, amount i s ∂tabZ _) = _
  by_cases zero : (cents o f ζ).seats d l = 0
  · have vanish (i s) : amount i s = 0 := not_ne_iff.mp (fun ne => (src ne).2.2.2 zero)
    simp only [vanish, integralZ_zero, Finset.sum_const_zero, zero]
  · have hd := h.customer _ hl zero
    obtain ⟨i₀, s₀, _, w⟩ := h.stage.witness hd
    have only {i s} (ne : amount i s ≠ 0) : i₀ = i ∧ s₀ = s := by
      obtain ⟨cash, word, mark, _⟩ := src ne
      exact h.stage.sole hd w cash word.symm mark
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ i₀)]
    · rw [tabInt_single s₀ (fun _ he => not_ne_iff.mp (fun ne => he (only ne).2.symm))]
      unfold amount payment
      rw [ite_eq_left w.cash, seats_mask, h.stage.one w, one_smul, h.seats _ hl,
        ite_eq_left w.word.symm, w.cash]
    · intro i _ hi
      have vanish (s) : amount i s = 0 := not_ne_iff.mp (fun ne => hi (only ne).1.symm)
      simp only [vanish, integralZ_zero]

variable [IntegrationTheory]

theorem total :
    packetSum (payment o c f true) + packetSum (payment o c f false) =
      packetSum (cents o f) := by
  have ok (i) := h.latch.tab (fun s => h.cabin i s) (h.lift i)
  refine h.latch.ext (h.latch.add (ok _) (ok _))
    (h.latch.tab h.cabin_cents (h.latch.cents_lift h.base)) fun d l hl => ?_
  have e (i) := (h.latch.out_tab (fun s => h.cabin i s) (h.lift i) d l).trans
    (tabInt_fiberwise LiftsOn.id.snd.fst (h.lifts_seat i d l)).symm
  rw [linear_seats.map_add, Pi.add_apply, Pi.add_apply, e true, e false,
    h.latch.out_tab h.cabin_cents (h.latch.cents_lift h.base), ← integralZ_add]
  exact congrArg (integralZ _) (funext fun ζ => by
    have w := h.fiber (d := d) ζ hl
    rwa [Fintype.sum_bool] at w)

theorem pay : f = ∑ i : Bool, collected (payment o c f i) := by
  rw [Fintype.sum_bool]
  unfold collected
  rw [add_add_add_comm, ← linear_companion.map_add, h.total,
    h.latch.positive h.base h.bill.real, h.bill.off]

end Desk

/-! ## Assembly -/

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [Geo.Locate] [Wire]

theorem solution (h : Stage o.toJar) (wide : 0 ≤ o.wide) (clasp : Clasp o) : Locket o := by
  intro d r older f bill ray q p
  let c : Call b := ⟨r,d,older⟩
  have desk : Desk o c f := ⟨h, wide, clasp.latch c.valid rfl, bill, ray⟩
  exact ⟨payment o c f, desk.pay, fun i => ⟨desk.price i p, desk.lift i,
    fun s => ⟨desk.eligible i s, desk.packs i s⟩⟩⟩
end Locket
end

section

open ZoomCalc Place Engine Engine.Kiln Symbol G.Head

public theorem buildLocket
    [Request] [Design] [Forecast] [Size] [Place.Socket] [Charter]
    [Touch.Battery] [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot]
    [Geo.Camera] [G.Bank] [Calder] [ClaspTheory]
    [GenericTheory] [IntegrationTheory] [ElemTheory] [Geo.Locate] [Wire] :
    LocketTheory where
  locket := by
    intro _ i _ o h
    have p := h.package
    obtain ⟨_, -, c⟩ := p.guide.sprite
    refine Locket.solution o ⟨?_, c.ready, c.toVenue, c.view, c.meter,
      p.authentic.lens.geometry, fun hs => p.authentic.admission hs⟩ ?_ h.clasp
    · change 0 < i.y.f
      eprice [i.y.pos]
    · rw [p.guide.width]; eprice [i.y.pos]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Elastic.Zeal.buildLocket

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal
