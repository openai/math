module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Pixel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Prelude
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Fresnel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraSlide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Common setting for constructing the EH design

We separate data from properties and develop the design without
further reference to the provenance of the setup (the era inputs).

This file also collects some of the basic consequences, like

* locating a cell by code and spacetime;
* descent to spacetime via nested masks;
* navigating through a slot, window and weather poses.

For ADS dann; F.D.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place
open scoped Matrix Classical

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b} {m : Menu}

/-! ## Setup -/

namespace Jar
variable (j)

/-- Basic setup. -/
structure Parcel : Prop where
  ready : b.Ready
  venue : j.a.Venue
  view : j.a.View
  bells : j.a.Bells
  tariff : j.a.Tariff
  receipt {c job} : j.a.works c job → j.a.Receipt c job
  geo : j.Geometry

end Jar

structure Backdrop (j : Jar b) where
  lens : Fresnel j
  f : j.a.Cell → KV 4 → K
  g : j.a.Cell → KV 4 → K

namespace Backdrop

variable (a : Backdrop j)

abbrev box := a.lens.box

/-- All settings. -/
structure Good [Size] [Socket] : Prop extends j.Parcel where
  optics : a.lens.Ready
  mask : j.a.Mask a.f a.g
  locator : j.Locator
  prelude : Prelude j
  fan : j.Fanfare
  copy : ∃ r, j.g.Copy r
  width : j.wide = b.d * c 13.55
  toll (h t) : j.toll h t ≤ b.i 2
  sway ⦃c job e⦄ : Anchor j c job e →
    ∀ {q}, Arc q → (∀ t ∈ delta, q t ∈ Glass.patch) →
    (∀ t ∈ delta, Price (Weather.dust b)
      ((j.a.lensAt c).port (q t) 1 - (j.a.lensAt c).port (q 0) 1)) →
      Pixelwise (fun t => a.lens.pixel c e (q t)) Arc
  span ⦃s : Show j⦄ ⦃p q g⦄ : b.Shutter p → b.Shutter q → Price b.d (q 3 - p 3) →
    s.LitUp (b.ann.pocketChart p) g → s.LitUp (b.ann.pocketChart q) g

end Backdrop

/-! ## Locating cells -/

omit [Request] [Design] [Forecast] [Zoom] in
theorem lift_pick {A R B S D : Type} [Reps A R] [Reps B S] [Reps D D] [StandardZ D]
    {f : A → D → B} {d : A → D} {U : Set A}
    (hf : LiftsOn f U) (hd : LiftsOn d U) :
    LiftsOn (fun x => f x (d x)) U :=
  ⟨fun x => hf.model x (hd.model x),
   fun a ha _ hx =>
    ((hf.models ha hx).apply (d a)).congr <|
      (hd.models ha hx).ev_standard.mono fun eq => by rw [← eq]⟩

private theorem held {s : Show j} {d c job e y}
    (u : s.Entry d c job e y) : y.Owned job :=
  fun _ hr => (u.witness.hit hr).job

namespace Jar.Parcel
variable (h : j.Parcel)

private theorem lift_owned {A R : Type} [Reps A R] {U : Set A}
    {y : A → Slate m K} {job : A → Job m}
    (hy : LiftsOn y U) (hi : ∀ x ∈ U, CartInt (y x)) (hj : LiftsOn job U) :
    LiftsOn (fun x => (y x).Owned (job x)) U := by
  have z : LiftsOn id (U ×ˢ (Set.univ : Set (Ray m))) := LiftsOn.id
  refine LiftsOn.all_tab (P := fun p : A × Ray m =>
    y p.1 p.2 ≠ 0 → p.2.node.job = job p.1) (LiftsOn.imp ?_ ?_)
  · exact ((lift_pick (hy.comp z.fst fun _ h => h.1) z.snd).eq_cartInt
        (.const 0) (fun p h i => hi _ h.1 ⟨p.2, i⟩) (fun _ _ => .zero)).not
  · exact (z.snd.standard fun r => r.node.job).eq (hj.comp z.fst fun _ h => h.1)

include h

theorem port {q} (hq : q ∈ Glass.patch) (c) : (j.a.lensAt c).port q ∈ j.a.window c := by
  have t := (h.venue.lit c).into hq
  rwa [h.venue.y_eq] at t

theorem locator [Wire] : j.Locator where
  lift := by
    let U := {z : Code b.page K × j.a.Cell | CartInt z.1}
    have z : LiftsOn id U := LiftsOn.id
    have i : ∀ x ∈ U, CartInt x.1.1 := fun _ hx i => hx (.inl i)
    have y := z.fst.fst
    have job := Wire.law.lifts_job.comp z.fst (fun _ hx => hx)
    have w := lift_pick (z.snd.post h.venue.read.works) job
    have l := (lift_pick (z.snd.post h.venue.read.lane) job).smul y
    have e := z.fst.snd.eq_cartInt l (fun _ hx i => hx (.inr i)) (fun _ hx k => by
      rcases k with ⟨_, _, _⟩
      exact (h.venue.int ..).mul (i _ hx _))
    have n := (y.eq_cartInt (.const 0) i (fun _ _ => .zero)).not
    exact (n.and ((lift_owned y i job).and (e.and w))).congr
      fun _ _ => propext ⟨fun ⟨n, o, e, w⟩ => ⟨n, o, e, w⟩, fun ⟨n, o, e, w⟩ => ⟨n, o, e, w⟩⟩
  single _ _ _ _ _ u v q r t :=
    (h.venue.unique_lane
      (h.geo.atlas.neighbors (h.port q _) (h.port r _) t)
      (smul_left_injective K u.ne (u.lane.symm.trans v.lane))).1
  anchor := by
    rintro c job e ⟨ne, s, _, d, y, u⟩
    obtain rfl := u.wire.symm
    have own := Wire.law.owned_rect (held u)
    have n : rect y ≠ 0 := mt (wire_eq_zero.mpr) ne
    have eq : (wire (j.a.lane c job) y).job = job := Wire.law.job_eq own n
    exact ⟨⟨n, by rw [eq]; exact own, by rw [eq]; rfl,
      by rw [eq]; exact u.slot.works⟩, eq⟩

end Jar.Parcel

/-! ## Patching -/

namespace Jar

variable (j)

/-- A master chart at this spacetime point and E code.
Only unique up to deck (or slide, when not using the axial deck fee). -/
structure Clue (X : KV 4) (e : Code b.page K) (c : j.a.Cell) (q : KV 4) : Prop where
  stamp : j.Stamp e c
  patch : q ∈ Glass.patch
  screen : j.a.screen c q = X

/-- Read in the selected chart if any. -/
def patch {B : Type} (X : KV 4) (e : Code b.page K) (z : B)
    (F : j.a.Cell → KV 4 → B) : B :=
  if h : ∃ p : j.a.Cell × KV 4, j.Clue X e p.1 p.2 then
    F h.choose.1 h.choose.2 else z

variable {j}

theorem read_patch {B : Type} (X : KV 4) (e : Code b.page K) (z : B) (F) :
    j.patch X e z F = z ∨ ∃ c q, j.Clue X e c q ∧ j.patch X e z F = F c q := by
  unfold patch
  split
  · rename_i h; exact .inr ⟨_, _, h.choose_spec, rfl⟩
  · exact .inl rfl

namespace Locator

theorem unique (h : j.Locator) {X e c c' q q'}
    (u : j.Clue X e c q) (v : j.Clue X e c' q') : c = c' :=
  h.single u.stamp v.stamp u.patch v.patch (u.screen.trans v.screen.symm)

theorem patch_eq (h : j.Locator) {B : Type} {X e c q} (u : j.Clue X e c q)
    {z : B} {F}
    (deck : ∀ w ∈ Glass.patch, j.a.screen c q = j.a.screen c w → F c q = F c w) :
    j.patch X e z F = F c q := by
  unfold patch
  split
  · rename_i t
    obtain rfl := h.unique u t.choose_spec
    exact (deck _ t.choose_spec.patch (u.screen.trans t.choose_spec.screen.symm)).symm
  · rename_i f
    exact (f ⟨(c, q), u⟩).elim

theorem patch_map {B W : Type} (g : B → W) (X e z F) :
    g (j.patch X e z F) = j.patch X e (g z) (fun c q => g (F c q)) := by
  unfold patch
  split <;> rfl

end Locator
end Jar

namespace Backdrop.Good

variable [Size] [Socket] {a : Backdrop j} (h : a.Good)
include h

section
variable {A R B S : Type} [Reps A R] [Reps B S] [Zero B]
variable {U : Set A} {e : A → Code b.page K}

abbrev Domain (j : Jar b) (U : Set A) (e : A → Code b.page K) :=
  {z : A × j.a.Cell × KV 4 | z.1 ∈ U ∧ j.Stamp (e z.1) z.2.1 ∧ z.2.2 ∈ Glass.patch}

/-- Pasting formulas in the cell frame and lifting them. -/
theorem lift_patch (he : LiftsOn e U) (int : ∀ x ∈ U, CartInt (e x))
    {F : A → j.a.Cell → KV 4 → B}
    (support : ∀ x ∈ U, ∀ c q, j.Stamp (e x) c → q ∈ Glass.patch →
      a.g c q = 0 → F x c q = 0)
    (eq : ∀ x ∈ U, ∀ X c q, j.Clue X (e x) c q → j.patch X (e x) 0 (F x) = F x c q)
    (lift : LiftsOn (fun z => F z.1 z.2.1 z.2.2) (Domain j U e)) :
    LiftsOn (fun z => j.patch z.2 (e z.1) 0 (F z.1)) (U ×ˢ Set.univ) := by
  apply h.mask.descent (useCell := fun x => j.Stamp (e x)) (F := fun x X => j.patch X (e x) 0 (F x))
  · have z : LiftsOn id (U ×ˢ (Set.univ : Set j.a.Cell)) := LiftsOn.id
    exact h.locator.lift.comp ((he.comp z.fst (fun _ u => u.1)).pair z.snd) fun _ u => int _ u.1
  · intro x hx X hn
    have ⟨c, q, u, t⟩ := (Jar.read_patch X (e x) 0 (F x)).resolve_left hn
    exact ⟨c, u.stamp, q, u.patch, u.screen, fun n =>
      hn (t.trans (support _ hx _ _ u.stamp u.patch n))⟩
  · exact lift.congr fun _ hx =>
      (eq _ hx.1 _ _ _ ⟨hx.2.1, hx.2.2, rfl⟩).symm

end

theorem deck {c q q'} (hq : q ∈ Glass.patch) (hq' : q' ∈ Glass.patch)
    (eq : j.a.screen c q = j.a.screen c q') :
    a.f c q = a.f c q' ∧ a.g c q = a.g c q' := by
  obtain ⟨_, _, rfl, _⟩ := h.geo.atlas.same_screen hq hq' eq
  exact ⟨(h.mask.slide c q hq ..).1.symm, (h.mask.slide c q hq ..).2.symm⟩

theorem zero_f {c q} (hq : q ∈ Glass.patch) (hg : a.g c q = 0) : a.f c q = 0 :=
  of_not_not fun n => zero_ne_one (hg.symm.trans (h.mask.nest hq n))

end Backdrop.Good

/-! ## Through a slot -/

namespace Backdrop

open Anchor

variable {s : Show j}
open Weather

theorem dust_le (b : Book) : dust b ≤ b.blank := by eprice [b.yr.pos]
theorem band_le (b : Book) : b.band ≤ 0.2*b.d := by eprice [b.yr.pos]

theorem x_pos {w : Widths} {u} (hw : w.Moderate b u) : 0 < w.x :=
  lt_of_lt_of_le (by eprice [b.yr.pos]) hw.x.1

theorem day_moderate (hs : s.Sound) : s.widths.Moderate b s.x :=
  have x : s.x ≤ 0.2*b.d := hs.x.2.trans (band_le b)
  have t : s.time ∈ Set.Icc 0 (0.2*b.d) :=
    ⟨le_trans (by eprice [b.yr.pos]) hs.time.1, hs.time.2.trans (by eprice [b.yr.pos])⟩
  ⟨⟨le_trans (by eprice [b.yr.pos]) hs.x.1, x⟩, t, hs.x.1, x⟩

theorem day_blank (hs : s.Sound) : b.blank ≤ s.widths.time :=
  le_trans (by eprice [b.yr.pos]) hs.time.1

theorem hazy_moderate (hs : s.Sound) : (Widths.hazy b).Moderate b s.x := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, (day_moderate hs).beat⟩ <;>
    simp only [Widths.hazy] <;> eprice [b.yr.pos]

theorem pad_pos (hs : s.Sound) : 0 < s.program.pad :=
  lt_of_lt_of_le (by eprice [b.yr.pos]) hs.program.pad.1

theorem pulse_pos (hs : s.Sound) : 0 < s.program.pulse :=
  lt_of_lt_of_le (by eprice [b.yr.pos]) hs.program.pulse.1

theorem pulse_le (hs : s.Sound) : s.program.pulse ≤ b.band :=
  hs.program.pulse.2.trans (by eprice [b.yr.pos])

variable {d : SeatPoint} {c : j.a.Cell} {job : Job b.page}
variable {e : Code b.page K} {y : Slate b.page K} {q : KV 4}

theorem pulse (hs : s.Sound) (u : s.Active d c job) : High 0 (j.beat d - j.a.pulse c job) :=
  u.slot.pulse.high (pulse_pos hs)

theorem base {q : KV 4} (hq : q ∈ seats j c e) : q ∈ j.a.Seats c := by
  unfold seats at hq
  split at hq
  · exact hq.1
  · exact hq

theorem anchor (hs : s.Sound) (u : s.Entry d c job e y) (ne : e ≠ 0) :
    Anchor j c job e := ⟨ne, s, hs, d, y, u⟩

theorem clue (u : j.Point c d q) (st : j.Stamp e c) : j.Clue d.2.2 e c q :=
  ⟨st, u.stalls.1, u.screen⟩

namespace Good
variable [Size] [Socket] {a : Backdrop j} (h : a.Good)
include h

theorem d_pos : 0 < b.d := h.tariff.d

theorem admission (hs : s.Sound) : s.Admission :=
  h.fan.admission hs (h.prelude.veil hs)

theorem appears (u : Anchor j c job e) : a.lens.Appears c e :=
  h.optics.appears u

theorem stamp (u : Anchor j c job e) : j.Stamp e c := (h.locator.anchor u).1

theorem active_point (u : s.Active d c job) : ∃ q, j.Point c d q :=
  let ⟨q, p, _⟩ := h.geo.seating.center u.lit u.slot.window
  ⟨q, p⟩

theorem lattice (u : Anchor j c job e) : CartInt e :=
  let ⟨_, _, hs, _, _, v⟩ := u
  (h.fan.presence hs |>.ticket v).1

theorem single_job (u : Anchor j c job e) (single : e.Single) : e.point.node.job = job :=
  let ⟨_, _, hs, _, _, v⟩ := u
  ((h.fan.grammar hs).single v single).1

theorem works (u : Anchor j c job e) : j.a.works c job :=
  (h.locator.anchor u).2 ▸ (h.stamp u).works

theorem ray (u : Anchor j c job e) (single : e.Single) :
    j.a.works c e.point.node.job := by
  rw [h.single_job u single]
  exact h.works u

theorem stands (hs : s.Sound) (u : s.Active d c job) {r}
    (hr : s.Hit d c job r) (hq : j.Point c d q) :
    q ∈ j.a.rowSeats c r :=
  (h.geo.layout.born r (by rw [hr.job]; exact u.slot.works) hq.stalls
    (by rw [← (h.geo.seating.seated hq).intercept r]
        exact Price.high hr.onRay (pad_pos hs))).1

theorem sits (hs : s.Sound) (u : s.Entry d c job e y) (ne : e ≠ 0)
    (hq : j.Point c d q) : q ∈ seats j c e := by
  unfold seats
  split
  · rename_i t
    exact h.stands hs ((h.fan.grammar hs).single u t).2.2.active
      ((h.fan.grammar hs).single u t).2.2.hit hq
  · obtain ⟨r, hr⟩ : ∃ r, y r ≠ 0 := by
      by_contra! n
      exact ne (by rw [← u.wire, show y = 0 from funext n, map_zero])
    exact (h.stands hs u.toActive (u.witness.hit hr) hq).1

/-- Atlas point through a patch screen already lit. -/
theorem screen_point (pq : q ∈ Glass.patch) (scr : j.a.screen c q = d.2.2)
    (lit : b.Lit d.2.2) : j.Point c d q :=
  ⟨⟨pq, (h.geo.aperture.lit (h.geo.atlas.here (h.toParcel.port pq c))).mp
    (show b.Lit (j.a.screen c q) by rw [scr]; exact lit)⟩, scr⟩

/-- If the chart was obtained otherwise, an entry must be in it.
Useful for detecting voices while scanning. -/
theorem forced (hs : s.Sound) {c'} (u : s.Entry d c' job e y) (ne : e ≠ 0)
    (w : j.Clue d.2.2 e c q) : c = c' ∧ j.Point c d q :=
  let ⟨_, p⟩ := h.active_point u.toActive
  ⟨h.locator.unique w (clue p (h.stamp (anchor hs u ne))),
    h.screen_point w.patch w.screen u.lit⟩

/-! ## The rail

Here we work out consequences for the geometry of a nonlocal term.
First consider the row through any two of its points:
moving along the row preserves membership in a slot for that ray.
-/

theorem level {c q} (hq : q ∈ Glass.patch) :
    b.ann.level (j.a.screen c q) = (j.a.lensAt c).port q 2 :=
  h.geo.aperture.level (h.geo.atlas.here (h.toParcel.port hq c))

theorem taper_stalls (hq : q ∈ Glass.patch)
    (ht : a.box.lid (b.ann.level (j.a.screen c q)) ≠ 0) :
    q ∈ j.a.Stalls c := by
  have hw := h.toParcel.port hq c
  have hp := h.geo.atlas.here hw
  refine ⟨hq, (h.geo.aperture.lit hp).mp ((h.geo.aperture.lit_iff _).mpr
    ⟨(Dial.admit_pocket h.ready.regular (h.geo.aperture.wide hp)).mpr
      (h.geo.atlas.ap hw), ?_, h.optics.taper.floor ht⟩)⟩
  rw [h.geo.aperture.level hp]; exact hw.1

theorem decoded (hs : s.Sound) (u : s.Entry d c job e y) (t : e.Single) :
    s.Speaks d (ticketStem j c e) ∧ (ticketStem j c e).code = e :=
  let v := (h.fan.grammar hs).single u t
  ⟨v.2.2, show wire (j.a.lane c e.point.node.job) (e.point.put e.phrase) = e by
    rw [v.1]; exact v.2.1⟩

end Good

/-- Same row (not necessarily inside). -/
def Thread (j : Jar b) (c : j.a.Cell) (r : Ray b.page) (q q' : KV 4) : Prop :=
  q' = move j.a c r q (q' 3 - q 3)

variable {q' : KV 4} {r : Ray b.page} {k : Stem j.a}

namespace Thread

theorem go (j : Jar b) (c r q t) : Thread j c r q (move j.a c r q t) := by
  simp [Thread, move, Line.ruling]

theorem symm (u : Thread j c r q q') : Thread j c r q' q := by
  unfold Thread move at *
  rw [← neg_sub (q' 3), neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq]
  exact u.symm

theorem intercept (u : Thread j c r q q') :
    j.a.intercept c r q' = j.a.intercept c r q :=
  let t := congrFun (tuple_move j.a c r q (q' 3 - q 3) 0 0) 0
  Eq.trans (congrArg (j.a.intercept c r) u) t

end Thread

structure Bridge (j : Jar b) (c : j.a.Cell) (r : Ray b.page)
    (d d' : SeatPoint) (q q' : KV 4) : Prop where
  thread : Thread j c r q q'
  left : j.Point c d q
  right : j.Point c d' q'
  sky : d.1 = d'.1
  clock : d.2.1 = d'.2.1

variable {d' : SeatPoint}

theorem Bridge.symm (u : Bridge j c r d d' q q') : Bridge j c r d' d q' q :=
  ⟨u.thread.symm, u.right, u.left, u.sky.symm, u.clock.symm⟩

theorem Bridge.eq (u : Bridge j c r d d' q q') : j.patron c d q' = d' :=
  Prod.ext u.sky (Prod.ext u.clock u.right.screen)

theorem page_theme (vis : k.r.Visible k.x) (ξ p) :
    j.a.theme k.c k.page ξ p = j.a.note k.c k.r k.x ξ p := by
  unfold Atlas.theme Stem.page
  rw [Finset.sum_eq_single k.r]
  · simp [Ray.put, vis.eq]
  · intro r _ ne
    simp [Ray.put, ne, Atlas.note]
  · simp

namespace Good

open scoped ComplexConjugate

variable [Size] [Socket] {a : Backdrop j} (h : a.Good)
include h

theorem return_row (hw : j.a.works c r.node.job) (u : Thread j c r q q')
    (hq : q ∈ j.a.Stalls c) (hq' : q' ∈ j.a.rowSeats c r) : q ∈ j.a.rowSeats c r :=
  (h.geo.layout.born r hw hq (u.intercept ▸ hq'.2)).1

theorem along (hs : s.Sound) (b' : Bridge j k.c k.r d d' q q')
    (u : s.Speaks d k) :
    s.Speaks d' k ∧
    j.pen k.c k.job d' q' - q' = j.pen k.c k.job d q - q ∧
    j.time k.c k.job d' q' = j.time k.c k.job d q := by
  have w := u.active.slot.works
  have l := h.geo.seating.seated b'.left
  have v := h.geo.seating.seated b'.right
  have t : High b.band (j.a.mark k.c k.job q' - j.a.mark k.c k.job q) := by
    rw [b'.thread]
    exact (h.geo.move k.r w b'.left.stalls.1
      (b'.right.stalls.1.2.sub b'.left.stalls.1.2)).2
  have diff := t.mono (pulse_le hs)
  have g := l.patron k.job b'.right.stalls (pulse hs u.active) (diff.mono (pulse_pos hs).le)
  rw [b'.eq] at g
  have p : Price s.program.pulse (j.beat d' - j.a.pulse k.c k.job) := by
    rw [← sub_add_sub_cancel (j.beat d') (j.beat d), g.1]
    exact diff.price.add u.active.slot.pulse
  refine ⟨⟨⟨v.lit, w, u.active.slot.booked, v.shutter, v.window, p⟩,
    u.visible, u.ne, u.budget, u.hit.job, u.hit.allows, ?_⟩, g.2⟩
  unfold Program.OnRay
  rw [v.intercept, b'.thread.intercept, ← l.intercept]
  exact u.hit.onRay

theorem carries (hs : s.Sound) (b' : Bridge j k.c k.r d d' q q')
    (u : s.Speaks d k) (t : s.Admits d k.word) :
    s.Admits d' k.word := by
  refine (h.admission hs).affordable.pay (h.along hs b' u).1.entry t.budget ?_ t.cellar
  rw [← b'.right.screen]
  apply h.span b'.left.stalls.2 b'.right.stalls.2
  · rw [← sub_sub_sub_cancel_right _ _ (j.a.y k.c)]
    exact (h.toParcel.port b'.right.stalls.1 k.c).2.sub (h.toParcel.port b'.left.stalls.1 k.c).2
  · rw [← Atlas.screen, b'.left.screen]
    exact t.light

theorem fee_eq (hs : s.Sound) (u : s.Speaks d k) (hq : j.Point k.c d q) :
    s.fee d k = s.dye d k.word *
      KC.phase (j.a.theme k.c k.page (j.beat d) (j.booth k.c d q)) := by
  have z := h.geo.seating.seated hq
  rw [Show.fee, ← page_theme u.visible, (h.fan.usher.screened hs) u.entry z.view z.screen]

theorem ratio_eq (hs : s.Sound) (b' : Bridge j k.c k.r d d' q q')
    (u : s.Speaks d k) :
    s.fee d k * conj (s.fee d' k) =
    s.dye d k.word * conj (s.dye d' k.word) *
      KC.phase (j.a.tel k.c k.page q - j.a.tel k.c k.page q') := by
  obtain ⟨v, p, t⟩ := h.along hs b' u
  rw [h.fee_eq hs u b'.left, h.fee_eq hs v b'.right, map_mul, mul_mul_mul_comm]
  rw [KC.conj_phase, ← KC.phase_add, ← sub_eq_add_neg]
  have w := (h.receipt u.active.slot.works).ticket (held u.entry)
  rw [sub_eq_sub_iff_sub_eq_sub.mpr
    ((h.geo.seating.seated b'.left).theme_sub h.bells w p t).symm]

end Good

/-! ## Sampling

Every relevant sample bills its parent. For day bookkeeping,
we need that the billed backward step doesn't move *forward* in
day (within infinitesimal error), and that at its destination,
the child point, the ray is already born.
-/

omit [Request] [Design] [Forecast] in
/-- A fuzzy comparison in a bounded interval gives infinitesimals.
We apply it in units of one day. -/
private theorem fuzzy_step {x y : K} (f : Fuzzy x y) (p : 0 < y)
    {t : ℝ} (c : y ≤ K.real t) :
    max (x-y) 0 ≺ₖ 1 := by
  rw [kstrict_one_iff, abs_of_nonneg (le_max_right ..)]
  intro r hr
  have ht : 0 < t := K.real_strictMono.lt_iff_lt.mp (by rw [map_zero]; exact p.trans_le c)
  have e := f (r/2/t) (by positivity)
  rw [abs_of_pos p] at e
  apply max_lt
  · apply lt_of_le_of_lt (sub_le_iff_le_add'.mpr e)
    have pos : 0 < K.real (r/2/t) := by rw [← map_zero K.real]; apply K.real_strictMono; positivity
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left c pos.le)
    rw [← map_mul, div_mul_cancel₀ _ ht.ne']
    exact K.real_strictMono (half_lt_self hr)
  · simpa only [map_zero] using K.real_strictMono hr

/-- Step and day billing. -/
structure Errand (j : Jar b) (c : j.a.Cell) (r : Ray b.page) (X Y : KV 4) : Prop where
  step : b.Step X Y
  day : max (j.a.cartDay Y - j.a.cartDay X) 0 ≺ₖ 1
  birth : max (j.a.birth c r.node - j.a.cartDay Y) 0 ≺ₖ 1

theorem Errand.inside {X Y} (u : Errand j c r X Y) (t : s.Open X) : s.Open Y := by
  rcases t with ne | lt
  · exact .inl ne
  right
  change max (j.a.cartDay X - 0.45) 0 ≺ₖ 1 at lt
  change max (j.a.cartDay Y - 0.45) 0 ≺ₖ 1
  exact KBound.trans_strict (KBound.of_le (le_max_right ..) <| max_le
    ((sub_add_sub_cancel _ (j.a.cartDay X) _).symm.le.trans
      (add_le_add (le_max_left _ 0) (le_max_left _ 0)))
    (add_nonneg (le_max_right ..) (le_max_right ..))) (u.day.add lt)

namespace Good

variable [Size] [Socket] {a : Backdrop j} (h : a.Good)
include h

theorem span_errand (w : j.a.works c r.node.job) (hq : q ∈ j.a.rowSeats c r)
    {s} (hs : s ∈ a.box.schedule.span c r.node (q 3)) :
    let q' := (a.box.schedule.rail c r q).curve s
    q' ∈ j.a.rowSeats c r ∧ Errand j c r (j.a.screen c q) (j.a.screen c q') := by
  intro q'
  have rd := h.optics.schedule.ready r w hq
  have v := rd.spans hs
  have step := rd.extent hs
  let x := (j.a.lensAt c).port q 2
  let y := (j.a.lensAt c).port q' 2
  let sc := j.a.stretch * b.δ^2
  have pos : 0 < sc := mul_pos h.venue.pos (pow_pos h.tariff.δ_pos 2)
  let N : K := Rung.steps b.page + 2
  let B := j.a.birth c r.node
  have fy : Fuzzy (y/sc) (N-B) := by
    have f : Fuzzy y ((N-B) * sc) :=
      (h.geo.layout.born r w v.1.1 v.2).2
    simpa only [mul_inv_cancel_right₀ pos.ne', div_eq_mul_inv] using
      f.mul_right (inv_nonneg.mpr pos.le)
  have fx : Fuzzy (x/sc) (y/sc) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact step.2.mul_right (inv_nonneg.mpr pos.le)
  have yp := div_pos (show 0 < y from (h.geo.aperture.depth v.1.1.2).2.1) pos
  have bn := fy.pos yp
  have cap : N-B ≤ K.real (Rung.steps b.page + 3) := by
    have z : (r.node.date.val : K) - 0.33 ≤ B := h.geo.layout.later r.node w
    dsimp only [N]
    rw [map_add, map_natCast, map_ofNat]
    linarith only [z, Nat.cast_nonneg (α := K) r.node.date.val]
  have cy : y/sc ≤ K.real (2*(Rung.steps b.page + 3)) := by
    rw [map_mul, map_ofNat]
    exact (fy.two_mul bn.le).trans (by gcongr)
  refine ⟨v, ⟨_, _, hq.1.1.2, v.1.1.2, rfl, rfl, step⟩, ?_, ?_⟩
  · rw [Atlas.cartDay, Atlas.cartDay, h.level v.1.1.1, h.level hq.1.1.1]
    change max (N-y/sc - (N-x/sc)) 0 ≺ₖ 1
    rw [sub_sub_sub_cancel_left]
    exact fuzzy_step fx yp cy
  · rw [Atlas.cartDay, h.level v.1.1.1]
    change max (B-(N-y/sc)) 0 ≺ₖ 1
    rw [show B-(N-y/sc) = y/sc - (N-B) by abel]
    exact fuzzy_step fy bn cap

theorem price_ruling (w : j.a.works c r.node.job) :
    Price 0 (j.a.line c r).ruling := by
  have n : 0 ≤ b.narrow := by eprice [b.yr.pos]
  have t := (h.venue.turf w).line (r := r) rfl
  unfold Line.ruling
  have p := t.z.mono n
  intro i
  fin_cases i
  · change Price 0 (j.a.line c r).cost
    unfold Line.cost
    zprice [p, t.x]
  · exact p
  · exact t.x
  · exact Price.one

end Good

open T.Glide

omit [Request] [Design] [Forecast] in
theorem price_flat (v : KV 4) (h : v ∈ Glass.patch) :
    Price 0 (slide (-v 0) (-v 1) v) := by
  intro i
  fin_cases i <;> simp [slide]
  · exact h.1
  · exact h.2

namespace Good

variable [Size] [Socket] {a : Backdrop j} (h : a.Good)
include h

/-- For any two points in a row the port difference is small.
This is useful even for samples run up to zero weights. -/
theorem booth_price (w : j.a.works c r.node.job)
    (u : Bridge j c r d d' q q') :
    Price (0.8*b.d) (j.booth c d q - j.booth c d' q') := by
  have dif : Price 0 (q' - q) := by
    have p := (u.right.stalls.1.2.sub u.left.stalls.1.2).smul (h.price_ruling (r := r) w)
    rw [u.thread, move, add_sub_cancel_left]
    rwa [add_zero] at p
  have g := h.venue.lit c
  have p := price_flat q u.left.stalls.1
  have p' : Price 0 (slide (-q 0) (-q 1) q') := by
    simpa only [slide, ← add_assoc, sub_add_cancel] using dif.add p
  have t := (g.drift p).sub (g.drift p')
  rw [sub_sub_sub_cancel_right, g.slide_eq, g.slide_eq,
    slide, slide, add_sub_add_right_eq_sub] at t
  rw [Jar.booth, Jar.booth, Book.fly, Book.fly, u.sky,
    slide, slide, add_sub_add_right_eq_sub]
  exact t.mono (by linarith only [h.d_pos])

end Good

/-! ## Two-sample representation -/

variable (a : Backdrop j)

def fetch (c : j.a.Cell) (r : Ray b.page) (p : Bool) (q : KV 4) (t : K) : KV 4 :=
  (a.box.schedule.rail c r q).curve (a.box.schedule.sample p c r.node (q 3) t)

def weight (c : j.a.Cell) (r : Ray b.page) (take p : Bool) (q : KV 4) (t : K) : K :=
  (bif take then a.box.schedule.weightT else a.box.schedule.weightC)
    p c r.node (q 3) t

theorem thread (c r p q t) : Thread j c r q (a.fetch c r p q t) :=
  Thread.go ..

theorem fetch_slide (c r p q t u v) :
    a.fetch c r p (slide u v q) t = slide u v (a.fetch c r p q t) := by
  simp only [fetch, Schedule.rail, move, slide]
  have h : (q + ![u, v, 0, 0]) 3 = q 3 := by simp
  rw [h, add_right_comm]

theorem weight_slide (c r take p q t u v) :
    a.weight c r take p (slide u v q) t = a.weight c r take p q t := by
  simp [weight, slide]

variable {a}

namespace Good

variable [Size] [Socket] (h : a.Good)
include h

theorem license (w : j.a.works c r.node.job) : a.box.schedule.Licensed c r.node :=
  h.optics.schedule.licensed _ w

theorem fetch_patch (w : j.a.works c r.node.job) (pq : q ∈ Glass.patch) (p t) :
    a.fetch c r p q t ∈ Glass.patch :=
  (h.geo.move r w pq (((h.license w).sample_price p _ t pq.2).sub pq.2)).1

theorem fetch_sits (w : j.a.works c r.node.job) (hq : q ∈ j.a.rowSeats c r)
    {take p t} (ne : a.weight c r take p q t ≠ 0) :
    a.fetch c r p q t ∈ j.a.rowSeats c r ∧
      Errand j c r (j.a.screen c q) (j.a.screen c (a.fetch c r p q t)) :=
  h.span_errand w hq
    ((h.optics.schedule.ready r w hq).sample p t
      (by cases take; exact .inl ne; exact .inr ne))

/-! ## Pose through a fetch

Starting with a sample fetching from the child, through a motion of
the parent we can follow through with a matching pose of the child.
Fee ratio and weight are regular.
-/

section

open scoped ComplexConjugate

variable (hs : s.Sound)
variable {w : Widths} (hw : w.Moderate b s.x)
variable {d : K → SeatPoint} {q : K → KV 4}
include hs hw

theorem persists (v : s.ZoomPose (w.scope b) d) {x y}
    (hx : x ∈ delta) (hy : y ∈ delta) (u : s.Speaks (d x) k) :
    s.Speaks (d y) k := by
  have t := (h.prelude.awake hs).posed hw v hx hy u.entry
  have r := (h.fan.grammar hs).read u
  have z := (h.decoded hs t r.single).1
  rwa [ticketStem, r.point, r.phrase] at z

theorem fetching (v : j.Track w s.x k.c d q) (u : s.Speaks (d 0) k)
    (p t) (st : ∃ x ∈ delta, a.fetch k.c k.r p (q x) t ∈ j.a.Stalls k.c) :
    let q' := fun x => a.fetch k.c k.r p (q x) t
    let d' := fun x => j.patron k.c (d x) (q' x)
    j.Track w s.x k.c d' q' ∧
    (∀ take, Arc fun x => a.weight k.c k.r take p (q x) t) ∧
    Arc fun x => s.fee (d x) k * conj (s.fee (d' x) k) := by
  intro q' d'
  have work := u.active.slot.works
  have l := h.license (r := k.r) work
  have price := (v.point zero_mem_delta).stalls.1.2
  have arc := v.arc.apply 3
  have mp : Set.MapsTo (fun x => q x 3) delta (disc w.x (q 0 3)) :=
    fun _ hx => ((h.geo.weather.tracking hw v).spatial hx).2
  have mp' : Set.MapsTo (fun x => q x 3) delta (disc 0 (q 0 3)) :=
    mp.mono_right (disc_anti (x_pos hw).le)
  obtain ⟨sa, sm⟩ := l.sample_width p t _ price
  let e := fun x => a.box.schedule.sample p k.c k.r.node (q x 3) t - q x 3
  have me : Set.MapsTo e delta (disc w.x (e 0)) := by
    intro x hx
    rw [mem_disc]
    dsimp only [e]
    rw [sub_sub_sub_comm]
    exact (mem_disc.mp (sm w.x (x_pos hw).le _ (mp hx))).sub (mem_disc.mp (mp hx))
  have f : j.Track w s.x k.c d' q' :=
    h.geo.weather.shift k.r hw hs.x.2 v (pulse hs u.active) work e
      ((sa arc mp').sub arc)
      ((l.sample_price p _ t price).sub price) me st
  refine ⟨f, ?_, ?_⟩
  · have wa := l.weight p t _ price
    rintro (_|_)
    · exact wa.1 arc mp'
    · exact wa.2 arc mp'
  · have B : ∀ x ∈ delta, Bridge j k.c k.r (d x) (d' x) (q x) (q' x) :=
      fun _ hx => ⟨a.thread .., v.point hx, f.point hx, rfl, rfl⟩
    apply (h.fan.purse hs).ratio w k hw v f u (h.along hs (B _ zero_mem_delta) u).1
      (fun _ hx => h.booth_price work (B _ hx))
    intro delay x _
    have root := hs.program.root_of_delay u.hit.allows delay
    have z : k.r.node.kind = .cut ∨ k.r.node.kind = .star := by
      rw [root]
      exact (hs.program.delay delay).1
    have eq : e x = e 0 :=
      (l.fixed z ..).trans (l.fixed z ..).symm
    change q x - (q x + e x • _) = q 0 - (q 0 + e 0 • _)
    rw [eq]
    abel

end

/-! ## Joint lifts -/

section

variable {A R : Type} [Reps A R] {U : Set A}
    {c : A → j.a.Cell} {q : A → KV 4} {r : A → Ray b.page} {t : A → K}

theorem lift_fetch (p : Bool) (c' : LiftsOn c U) (r' : LiftsOn r U) (ql : LiftsOn q U)
    (t' : LiftsOn t U) :
    LiftsOn (fun x => a.fetch (c x) (r x) p (q x) (t x)) U := by
  have s := (c'.pair ((r'.standard fun v => v.node).pair ((ql.apply 3).pair t'))).post
    (h.optics.schedule.sample p)
  have z := lift_pick (c'.post h.venue.read.vZ) r'
  have u := lift_pick (c'.post h.venue.read.vX) r'
  have v : LiftsOn (fun x => (j.a.line (c x) (r x)).ruling) U := by
    refine .pi fun i => ?_
    fin_cases i
    · exact ((z.pow 2).add (u.pow 2)).div (.const 2) (by intros; norm_num)
    · exact z
    · exact u
    · exact .const 1
  exact ql.add ((s.sub (ql.apply 3)).smul v)

theorem lift_weight (take p : Bool) (c' : LiftsOn c U) (r' : LiftsOn r U) (ql : LiftsOn q U)
    (t' : LiftsOn t U) :
    LiftsOn (fun x => a.weight (c x) (r x) take p (q x) (t x)) U := by
  have v := c'.pair ((r'.standard fun v => v.node).pair ((ql.apply 3).pair t'))
  cases take
  · exact v.post (h.optics.schedule.weightC p)
  · exact v.post (h.optics.schedule.weightT p)

variable (c' : LiftsOn c U) (ql : LiftsOn q U) (pq : ∀ x ∈ U, q x ∈ Glass.patch)
include c' ql pq

theorem lift_f : LiftsOn (fun x => a.f (c x) (q x)) U :=
  h.mask.inner.comp (c'.pair ql) fun _ hx => ⟨trivial, pq _ hx⟩

theorem lift_g : LiftsOn (fun x => a.g (c x) (q x)) U :=
  h.mask.outer.comp (c'.pair ql) fun _ hx => ⟨trivial, pq _ hx⟩

theorem lift_screen : LiftsOn (fun x => j.a.screen (c x) (q x)) U :=
  h.geo.atlas.lifts_screen.comp (c'.pair ql) fun _ hx => ⟨trivial, pq _ hx⟩

theorem lift_lid :
    LiftsOn (fun x => a.box.lid (b.ann.level (j.a.screen (c x) (q x)))) U :=
  let l := h.view.port.comp (c'.pair ql) (fun _ hx => ⟨trivial, pq _ hx⟩)
  ((l.apply 2).post h.optics.taper.lift).congr fun x hx => by rw [h.level (pq x hx)]

theorem lift_pixel {e : A → Code b.page K} (e' : LiftsOn e U) (int : ∀ x ∈ U, CartInt (e x)) :
    Pixelwise (fun x => a.lens.pixel (c x) (e x) (q x)) (fun g => LiftsOn g U) :=
  .of_entry fun _ hr => (h.optics.lifts.entry hr).comp (c'.pair (e'.pair ql))
    fun _ hx => ⟨int _ hx, pq _ hx⟩

end

/-! ## Dusting the aperture -/

section
variable (hs : s.Sound)
include hs

theorem track_entry {w : Widths} (hw : w.Moderate b s.x)
    {d} (v : s.ZoomPose (w.scope b) d)
    {t} (ht : t ∈ delta) (u : s.Entry (d t) c job e y) :
    ∃ q, j.Track w s.x c d q :=
  let ⟨_, pq⟩ := h.active_point u.toActive
  let ⟨q, tr, _⟩ := h.geo.weather.pose hw v ht pq (pulse hs u.toActive)
  ⟨q, tr⟩

omit h hs [Size] [Socket] in
private theorem beat (d : SeatPoint) (X : KV 4) :
    j.beat (j.ring d.1 (d.2.1 + j.yaw d.1 d.2.2) X) = j.beat d := by
  simp [Jar.beat, Jar.ring]

theorem dust_entry (u : s.Entry d c job e y)
    {p} (hp : b.Shutter p) (ip : b.ann.pocketChart p = d.2.2)
    {r} (hr : Arc r) (mr : Set.MapsTo r delta (ZoomCalc.box (frost b (dust b)) p)) :
    ∃ d' q, j.Track (Widths.hazy b) s.x c d' q ∧
      ∀ t ∈ delta, s.Entry (d' t) c job e y ∧ (d' t).2.2 = b.ann.pocketChart (r t) := by
  let ξ := d.2.1 + j.yaw d.1 d.2.2
  let d' := fun t => j.field d.1 ξ (r t)
  have u' : ∀ t ∈ delta, s.Entry (d' t) c job e y := fun t ht =>
    (h.prelude.awake hs).dust u (beat d _).symm hp ip rfl (mr ht)
  have v : s.ZoomPose ((Widths.hazy b).scope b) d' :=
    ⟨fun _ => d.1, fun _ => ξ, r, h.prelude.frost.hazy hp hr mr _, .const _,
      fun _ _ => mem_disc.mpr (by rw [sub_self]; exact .zero),
      fun _ _ => ⟨rfl, rfl, by simp [d', Jar.field, Jar.ring, IntK.zero]⟩⟩
  obtain ⟨q, tq⟩ := h.track_entry hs (hazy_moderate hs) v zero_mem_delta (u' 0 zero_mem_delta)
  exact ⟨d', q, tq, fun _ ht => ⟨u' _ ht, rfl⟩⟩

theorem warm_entry (u : s.Entry d c job e y) {scope} (sc : scope ∈ G.Wx.warm b.yr)
    {v p} (hp : G.Wx.Probe b.ann scope v p)
    (boxlet : ∃ t ∈ delta, b.Boxlet d.2.2 (b.ann.pocketChart (p t))) :
    ∃ d' q, j.Track (Widths.hazy b) s.x c d' q ∧
      ∀ t ∈ delta, s.Entry (d' t) c job e y ∧ (d' t).2.2 = b.ann.pocketChart (p t) := by
  obtain ⟨t, ht, e⟩ := boxlet
  obtain ⟨shut, mp⟩ := h.prelude.frost.warm sc hp ⟨t, ht, h.prelude.lens.boxlet e⟩
  refine h.dust_entry hs ((h.prelude.awake hs).boxlet u (beat d _).symm e) (shut t ht) rfl hp.arc ?_
  intro x hx i
  have le : frost b (dust b) i ≤ frost b b.blank i := by
    have k := dust_le b
    fin_cases i <;> simpa [frost]
  simpa only [sub_sub_sub_cancel_right] using ((mp hx i).sub (mp ht i)).mono le

end

theorem lid_arc {w : Widths} {u} (hw : w.Moderate b u) {d q} (v : j.Track w u c d q) :
    Arc (fun t => a.box.lid (b.ann.level (j.a.screen c (q t)))) := by
  have bk : ∀ t ∈ delta, j.booth c (d t) (q t) 2 = b.ann.level (j.a.screen c (q t)) := by
    intro _ ht
    rw [h.level (v.point ht).stalls.1]
    simp [Jar.booth, Book.fly, slide]
  have g := h.geo.weather.tracking hw v
  have l : Arc (fun t => a.box.lid (j.booth c (d t) (q t) 2)) :=
    h.optics.taper.hol (j.booth c (d 0) (q 0) 2) (g.arc.apply 2)
      fun _ ht => mem_disc.mpr ((g.week ht).2.2.1.mono (by linarith only [x_pos hw]))
  exact l.congr fun _ ht => congrArg _ (bk _ ht)

theorem pixel_arc {w : Widths} {u}
    (le : dust b ≤ w.time) (ne : Anchor j c job e)
    {d q} (v : j.Track w u c d q) :
    Pixelwise (fun t => a.lens.pixel c e (q t)) Arc :=
  h.sway ne v.arc (fun _ ht => (v.point ht).stalls.1)
    (fun _ ht => (v.probe.move ht 1).price.mono le)

end Good
end Backdrop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora
