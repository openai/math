module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Prelude.Drifter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Stability of seats and slots

For ADS `dann`: read an EH slot in any representative booth of its
cell; its availability, hit rays, and wages do not depend on the deck.
Slots and their admission possibilities stay available under many small
movements (pure sky slides, local poses, tiny motions in all variables).
We keep pulse and spatial tests separate, testing pulse modulo periods
and comparing spatial variables after recentering the sheet as necessary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Prelude

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

open ZoomCalc T.Glide Place Weather
open scoped Classical

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b} {s : Show j}

/-- G lamp control. -/
structure LampPost (j : Jar b) : Prop where
  soft_field {X h} : j.soft X h →
    ∃ p, p 2 ∈ G.Wx.field b.yr ∧ b.ann.pocketChart p = X
  soft_on {X h} : j.soft X h → j.g.On h X
  soft_near {p p'} : p ∈ b.ann.pocketBand → p' ∈ b.ann.pocketBand →
    High (2*b.d) (p' 2 - p 2) → High b.d (p' 3 - p 3) →
    let X := b.ann.pocketChart p
    let X' := b.ann.pocketChart p'
    ∀ h, j.soft X h → j.soft X' h ∧ ∀ st, j.hard st X h → j.hard st X' h

/-- Relative data for our seats. -/
structure Horn (j : Jar b) : Prop extends Screen j, LampPost j where
  venue : j.a.Venue
  bells : j.a.Bells
  tariff : j.a.Tariff
  meter : j.a.Meter
  view : j.a.View
  receipt {C job} : j.a.works C job → j.a.Receipt C job
  clearance {C job} : j.a.works C job → j.a.Gap C job
  timer {C job y} : j.a.works C job → Slate.Owned y job → j.a.timer C (rect y) = 0

/-! ### Pulses -/

section
omit [Request] [Design] [Forecast]

theorem dial_range (x) : Aurora.dial x ∈ Set.Ico 0 1 :=
  ⟨sub_nonneg.mpr (K.floor_le _), sub_lt_iff_lt_add'.mpr (K.lt_floor_add_one _)⟩

theorem dial_int (x) : IntK (Aurora.dial x - x) := by
  rw [Aurora.dial, sub_sub_cancel_left]
  exact (IntK.floor _).neg

theorem dial_eq {x y} (e : IntK (x-y)) : Aurora.dial x = Aurora.dial y := by
  refine sub_eq_zero.mp (int_tiny ?_ ?_)
  · rw [Aurora.dial, Aurora.dial, sub_sub_sub_comm]
    exact e.sub ((IntK.floor _).sub (IntK.floor _))
  · obtain ⟨l, r⟩ := dial_range x
    obtain ⟨m, s⟩ := dial_range y
    rw [abs_lt]
    constructor <;> karith [l, r, m, s]

end

theorem beat_range (j : Jar b) d : j.beat d ∈ Set.Icc 0 1 :=
  Set.Ico_subset_Icc_self (dial_range _)

theorem beat_ring (j : Jar b) v ξ X : j.beat (j.ring v ξ X) = Aurora.dial ξ := by
  simp [Jar.beat, Jar.ring]

abbrev fog (b : Book) := b.f / b.page.v 242.22

variable {d d' : SeatPoint} {p p' q q' : KV 4} {C : j.a.Cell} {job : Job b.page}
variable {e : Code b.page K} {y : Slate b.page K}

namespace Horn
variable (h : Horn j) (sound : s.Sound)
include h

theorem cheap : 0 < b.pad ∧ 10*b.pad < b.pulse ∧ 10*b.pulse < fog b ∧ fog b ≤ dust b := by
  have v := h.tariff.f
  refine ⟨?_, ?_, ?_, ?_⟩ <;> eprice [v]

theorem cheap_show (sound : s.Sound) :
    0 < s.program.pad ∧ s.program.pad ≤ s.program.pulse ∧ 0 < s.program.pulse ∧
    s.program.pulse ≤ fog b ∧ fog b ≤ s.x := by
  obtain ⟨p, P⟩ := sound.program.pad
  obtain ⟨q, Q⟩ := sound.program.pulse
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> karith [p, P, q, Q, sound.x.1, h.cheap, h.rates]

theorem pulse (sound : s.Sound) (a : s.Active d C job) :
    High 0 (j.beat d - j.a.pulse C job) :=
  a.slot.pulse.high (by karith [h.cheap_show sound])

theorem pulse_loc {x} (a : High 0 (x - j.a.pulse C job)) :
    x ∈ Set.Icc 0.1 0.4 := by
  obtain ⟨l, r⟩ := h.venue.pulse C job
  have m := a.abs_lt (ExactPrice.real (by norm_num : (1/10 : ℝ) ≠ 0)).low
  rw [map_div₀, map_one, map_ofNat, abs_of_pos (by norm_num : (0:K) < 1/10)] at m
  obtain ⟨p, q⟩ := abs_lt.mp m
  constructor <;> karith [l, r, p, q]

theorem pulse_eq {x y} (a : High 0 (x - j.a.pulse C job)) (r : y ∈ Set.Icc 0 1)
    (e : IntK (y-x)) : y = x := by
  refine sub_eq_zero.mp (int_tiny e (abs_lt.mpr ?_))
  obtain ⟨l, q⟩ := h.pulse_loc a
  constructor <;> karith [l, q, r.1, r.2]

theorem pulse_motion (sound : s.Sound) (a : s.Active d C job) {n}
    (p : High 0 n) (e : IntK (j.beat d' - j.beat d - n)) : j.beat d' - j.beat d = n := by
  rw [sub_eq_iff_eq_add]
  apply h.pulse_eq (C := C) (job := job) _ (beat_range ..)
  · rwa [add_comm, ← sub_sub]
  · rw [add_sub_assoc]
    exact p.add (h.pulse sound a)

end Horn

/-! ### Reading a booth -/

/-- Pocket representative before the sky slide. -/
structure Sample (b : Book) (d : SeatPoint) (p : KV 4) : Prop where
  shutter : b.Shutter p
  cart : b.ann.pocketChart p = d.2.2

structure Seat (j : Jar b) (C : j.a.Cell) (d : SeatPoint) (p : KV 4) :
    Prop extends Sample b d p where
  win : p ∈ j.a.window C

theorem Sample.lit (a : Sample b d p) : b.Lit d.2.2 := ⟨p, a.shutter, a.cart⟩

theorem fly_depth (b : Book) v p : b.fly v p 2 = p 2 := add_zero _
theorem fly_angle (b : Book) v p : b.fly v p 3 = p 3 := add_zero _

theorem win_fly (w : p ∈ j.a.window C) (v) : b.fly v p ∈ j.a.window C := by
  constructor
  · rw [fly_depth]; exact w.1
  · rw [fly_angle]; exact w.2

namespace Horn
variable (h : Horn j)
include h

theorem post (a : Sample b d p) :
    b.ann.pocketChart (b.fly d.1 p) = flight d.1 d.2.2 := by
  rw [h.fly_chart (h.band a.shutter), a.cart]

theorem port (C) (w : q ∈ Glass.patch) :
    (j.a.lensAt C).port q ∈ j.a.window C := by
  have g := (h.venue.lit C).into w
  rwa [h.venue.y_eq] at g

theorem back (w : p ∈ j.a.window C) :
    (j.a.lensAt C).back p ∈ Glass.patch ∧
    (j.a.lensAt C).port ((j.a.lensAt C).back p) = p := by
  rw [Atlas.window, ← h.venue.y_eq] at w
  exact ⟨(h.venue.lit C).into_back w, (h.venue.lit C).right w⟩

theorem at_point (u : j.Point C d q) : Seat j C d ((j.a.lensAt C).port q) :=
  ⟨⟨u.stalls.2, u.screen⟩, h.port C u.stalls.1⟩

theorem center (a : s.Active d C job) : ∃ q, j.Point C d q :=
  (h.geometry.seating.center a.lit a.slot.window).imp fun _ => And.left

theorem seat (a : s.Active d C job) : ∃ p, Seat j C d p := by
  obtain ⟨q, u⟩ := h.center a
  exact ⟨_, h.at_point u⟩

theorem here (a : s.Active d C job) :
    b.ann.pocketChart (j.here C d) = flight d.1 d.2.2 :=
  (h.geometry.seating.seated (h.center a).choose_spec).here

theorem seating (w : Seat j C d p) :
    ∃ q, j.Point C d q ∧ j.booth C d q = b.fly d.1 p :=

  h.geometry.seating.point (h.fly_shutter w.shutter _) (win_fly w.win _) (h.post w.toSample)

theorem spatial_here (w : Seat j C d p) :
    j.here C d 2 = p 2 ∧ j.here C d 3 = p 3 := by
  obtain ⟨q, t, f⟩ := h.seating w
  obtain ⟨z, -, g⟩ := (h.geometry.seating.seated t).deck
  constructor
  · simpa [slide, fly_depth] using congrFun (g.symm.trans f) 2
  · simpa [slide, fly_angle] using congrFun (g.symm.trans f) 3

theorem active (w : Seat j C d p) (x : j.a.works C job) (y : s.program.book C job)
    (z : Price s.program.pulse (j.beat d - j.a.pulse C job)) :
    s.Active d C job := by
  have k := h.geometry.seating.seated (h.seating w).choose_spec.1
  exact ⟨k.lit, x, y, k.shutter, k.window, z⟩

theorem back_slide (w : p ∈ j.a.window C) (t z) :
    ∃ u v, (j.a.lensAt C).back (slide t z p) = slide u v ((j.a.lensAt C).back p) := by
  obtain ⟨u, v, e⟩ := h.geometry.atlas.translate C t z
  obtain ⟨q, k⟩ := h.back w
  have l : slide u v ((j.a.lensAt C).back p) ∈ Glass.patch := by
    simpa [Glass.patch, slide] using! q
  exact ⟨u, v, by simpa [e, k] using (h.venue.lit C).left l⟩

theorem staged (sound : s.Sound) (u : j.Point C d q) {ξ}
    (k : ξ ∈ Set.Icc 0 1) (e : IntK (ξ - j.beat d)) (job) :
    s.Staged d C job (j.booth C d q) ξ := by
  have seat := h.geometry.seating.seated u
  have beat (a : s.Active d C job) : j.beat d = ξ :=
    (h.pulse_eq (h.pulse sound a) k e).symm
  refine ⟨⟨?_, ?_⟩, beat, fun r => ?_⟩
  · intro a
    rw [← beat a]
    exact {a.slot with shutter := h.fly_shutter u.stalls.2 _, window := seat.view}
  · intro g
    have b := h.pulse_eq (g.pulse.high (by karith [h.cheap_show sound]))
      (beat_range j d) (by simpa using e.neg)
    exact h.active (h.at_point u) g.works g.booked (b.symm ▸ g.pulse)
  · obtain ⟨z, -, eq⟩ := seat.deck
    obtain ⟨t, v, f⟩ := h.back_slide seat.window 0 z
    have on : s.program.OnRay C r (j.booth C d q) ↔ s.program.OnRay C r (j.here C d) := by
      rw [eq, Program.OnRay, Program.OnRay, f]
      simp [Atlas.intercept, slide]
    exact ⟨fun g => ⟨g.job, g.allows, on.mpr g.onRay⟩, fun g => ⟨g.job, g.allows, on.mp g.onRay⟩⟩

theorem lobby [ArcTheory] (sound : s.Sound) : s.Lobby where
  wide _ _ := h.light
  staged _ _ _ _ u := h.staged sound u
  tall C n w := by
    have g := (h.clearance w).tall (n := n) rfl
    apply Fuzzy.of_le
    change 1e-19 * (1e-14 * b.δ^2) ≤ _
    karith [g, sq_nonneg b.δ]

omit h in
theorem owned (a : s.Entry d C job e y) : Slate.Owned y job :=
  fun _ n => (a.witness.hit n).job

theorem theme_deck (work : j.a.works C job) (own : Slate.Owned y job)
    (int : ∀ r i, IntK (y r i)) (ξ) (w : p ∈ j.a.window C) {z}
    (hz : Turn (b.cashUnit * z)) :
    KC.phase (j.a.theme C y ξ (slide 0 z p)) = KC.phase (j.a.theme C y ξ p) := by
  have t := (h.receipt work).ticket own
  have e := KC.wave_eq_one_iff.mpr (IntK.mul hz (t.toll int))
  have m := h.tariff.mz.ne_zero
  have n := K.pi_pos.ne'
  rw [KC.wave, show 2 * K.pi * (b.cashUnit * z / (2*K.pi) * (j.a.toll C y / b.mz)) =
      z * Atlas.unit b * j.a.toll C y by
        unfold Book.cashUnit Atlas.unit; field_simp] at e
  rw [t.slide ξ w, zero_mul, add_zero, KC.phase_add, e, mul_one]

theorem screened : s.Screened := by
  intro d C job e y a p w f
  obtain ⟨z, -, t, rfl⟩ := h.geometry.atlas.deck a.slot.window w
    ((h.here a.toActive).trans f.symm)
  exact (h.theme_deck a.slot.works (owned a) (fun r => (a.witness.budget r).int)
    _ a.slot.window t).symm

end Horn

/-! ### Spatial tests -/

variable {r : ℝ}

/-- Anisotropic spatial motion. -/
def Touches (b : Book) (r : ℝ) (p q : KV 4) :=
  High (2*b.d+r) (q 2 - p 2) ∧ High (b.d+r) (q 3 - p 3)

theorem Touches.symm (k : Touches b r p q) : Touches b r q p :=
  ⟨k.1.sub_symm, k.2.sub_symm⟩

theorem Touches.dx (k : Touches b r p q) (hr : 0 ≤ r) : High (2*b.d) (q 2 - p 2) :=
  k.1.mono (le_add_of_nonneg_right hr)
theorem Touches.dy (k : Touches b r p q) (hr : 0 ≤ r) : High b.d (q 3 - p 3) :=
  k.2.mono (le_add_of_nonneg_right hr)

theorem Touches.win (k : Touches b r p q) (hr : 0 ≤ r)
    (w : p ∈ j.a.window C) : q ∈ j.a.window C :=
  ⟨by simpa using (k.dx hr).price.add w.1, by simpa using (k.dy hr).price.add w.2⟩

/-- Both a spatial and a beat test. -/
structure Move (j : Jar b) (r : ℝ) (d d' : SeatPoint) : Prop where
  rate : fog b ≤ r ∧ r ≤ 0.2*b.d
  touch : ∃ p p', Sample b d p ∧ Sample b d' p' ∧ Touches b r p p'
  pulse : ∃ n, High (fog b) n ∧ IntK (j.beat d' - j.beat d - n)

theorem Move.symm (k : Move j r d d') : Move j r d' d := by
  obtain ⟨p, p', a, a', t⟩ := k.touch
  obtain ⟨n, g, e⟩ := k.pulse
  refine ⟨k.rate, ⟨_, _, a', a, t.symm⟩, -n, g.neg, ?_⟩
  convert e.neg using 1; abel

namespace Horn
variable (h : Horn j)
include h

theorem r0 (k : Move j r d d') : 0 ≤ r := by karith [h.cheap, k.rate.1]

theorem open_move (k : Move j r d d') : s.Open d.2.2 ↔ s.Open d'.2.2 := by
  obtain ⟨p, p', a, a', t⟩ := k.touch
  apply h.open_level
  rw [← a.cart, ← a'.cart,
    h.geometry.aperture.level (h.geometry.aperture.shutter a.shutter),
    h.geometry.aperture.level (h.geometry.aperture.shutter a'.shutter)]
  exact t.dx (h.r0 k)

/-- Recenter on a seat once, uniformly for subsequent movements. -/
theorem recenter (act : s.Active d C job) (a : Sample b d p) :
    ∃ z : KV 4, ∀ ⦃d₁ p₁⦄, Sample b d₁ p₁ → High b.d (p₁ 3 - p 3) →
      Seat j C d₁ (p₁+z) := by
  obtain ⟨q, w⟩ := h.seat act
  have t := (Geo.Peer.of_chart h.regular (h.band w.shutter) (h.band a.shutter)
    (w.cart.trans a.cart.symm)).turn
  let z : KV 4 := ![0, 0, 0, q 3 - p 3]
  refine ⟨z, ?_⟩
  intro d₁ p₁ a₁ k

  have g : Geo.Peer b.ann (p₁+z) p₁ := .shift 0 0 t
  have s₁ := h.peer a₁.shutter g
  refine ⟨⟨s₁, (g.chart h.regular (h.band a₁.shutter) (add_zero _) (add_zero _)).trans a₁.cart⟩,
    s₁.depth, ?_⟩
  change Price _ (p₁ 3 + (q 3 - p 3) - _)
  convert k.price.add w.win.2 using 1; abel

theorem here_move (act : s.Active d C job) (k : Move j r d d') :
    (∃ p', Seat j C d' p') ∧ Touches b r (j.here C d) (j.here C d') := by
  obtain ⟨p, p', a, a', t⟩ := k.touch
  obtain ⟨z, f⟩ := h.recenter act a
  have w := f a (by rw [sub_self]; exact .zero)
  have w' := f a' (t.dy (h.r0 k))
  obtain ⟨x, y⟩ := h.spatial_here w
  obtain ⟨x', y'⟩ := h.spatial_here w'
  exact ⟨⟨_, w'⟩, by simpa [Touches, x, y, x', y'] using t⟩

/-- Use the meter for movements in the spatial Penrose variables. -/
theorem link (job) (w : p ∈ j.a.window C) :
    let q := (j.a.lensAt C).back p
    j.a.Link C job (j.a.mark C job q) p 0 q := by
  obtain ⟨a, e⟩ := h.back w
  have g := h.meter.write C job 0 a
  rw [Atlas.send, e] at g
  rwa [show slide 0 0 p = p by ext i; fin_cases i <;> exact add_zero _] at g

theorem intercept (work : j.a.works C job) {v : Ray b.page} (e : v.node.job = job)
    (x : High r (q' 2 - q 2)) (y : High r (q' 3 - q 3)) :
    High r (j.a.intercept C v q' - j.a.intercept C v q) := by
  rw [Atlas.intercept, Atlas.intercept, sub_sub_sub_cancel_right,
    sub_sub_sub_comm, ← mul_sub]
  exact x.sub (by simpa using ((h.venue.turf work).line e).x.mul_high y)

variable (sound : s.Sound)
include sound

theorem active_move (k : Move j r d d') (act : s.Active d C job) :
    s.Active d' C job := by
  obtain ⟨⟨p', w⟩, -⟩ := h.here_move act k
  apply h.active w act.slot.works act.slot.booked
  obtain ⟨n, g, e⟩ := k.pulse
  rw [← sub_add_sub_cancel _ (j.beat d),
      h.pulse_motion sound act (g.mono (by karith [h.cheap])) e]
  exact (g.price.mono (by karith [h.cheap_show sound])).add act.slot.pulse

theorem pen_move (k : Move j r d d') (act : s.Active d C job) :
    let q := (j.a.lensAt C).back (j.here C d)
    let q' := (j.a.lensAt C).back (j.here C d')
    High r (q' 2 - q 2) ∧ High r (q' 3 - q 3) :=
  (h.meter.gauge (h.link job (h.active_move sound k act).slot.window)
    (h.link job act.slot.window) k.rate.2).spatial.mp (h.here_move act k).2

theorem node_move (k : Move j r d d') (act : s.Active d C job)
    {n u} (hu : u ≤ r)
    (a : j.a.OnNode C ((j.a.lensAt C).back (j.here C d)) u n) :
    j.a.OnNode C ((j.a.lensAt C).back (j.here C d')) u n := by
  obtain ⟨x, y⟩ := h.pen_move sound k act
  exact ⟨by simpa using (x.price.mono hu).add a.1, by simpa using (y.price.mono hu).add a.2⟩

theorem hit_move (k : Move j r d d') (act : s.Active d C job) {v}
    (g : s.Hit d C job v) : s.Hit d' C job v := by
  obtain ⟨x, y⟩ := h.pen_move sound k act
  have p := h.intercept act.slot.works g.job x y
  refine ⟨g.job, g.allows, ?_⟩
  unfold Program.OnRay
  simpa using (p.price.mono (by karith [h.cheap_show sound, k.rate.1])).add g.onRay

theorem speaks_move (k : Move j r d d') {v} (g : s.Speaks d v) : s.Speaks d' v :=
  {g with active := h.active_move sound k g.active, hit := h.hit_move sound k g.active g.hit}

theorem entry_move (k : Move j r d d') (a : s.Entry d C job e y) : s.Entry d' C job e y :=
  ⟨h.active_move sound k a.toActive,
   ⟨a.witness.visible, a.witness.budget,
    fun ne => h.hit_move sound k a.toActive (a.witness.hit ne)⟩, a.wire⟩

end Horn

def Glow (j : Jar b) (X X' : KV 4) :=
  ∀ h, j.soft X h → j.soft X' h ∧ ∀ st, j.hard st X h → j.hard st X' h

theorem Glow.move (g : Glow j d.2.2 d'.2.2)
    (o : s.Open d.2.2 ↔ s.Open d'.2.2)
    (k : ∀ {C job e y}, s.Entry d C job e y ↔ s.Entry d' C job e y)
    {l} (a : s.Admits d l) : s.Admits d' l where
  budget := a.budget
  cellar := a.cellar
  entry ne := by
    obtain ⟨_, _, _, w⟩ := a.entry ne
    exact ⟨_, _, _, k.mp w⟩
  zero n := a.zero (mt o.mp n)
  copy n _ _ _ w := a.copy (mt o.mp n) (k.mpr w)
  light :=
    { soft := fun h ne => (g h (a.light.soft h ne)).1
      hard := fun h ne =>
        have t := a.light.soft h (fun e => ne (by rw [e]; rfl))
        (g h t).2 _ (a.light.hard h ne) }

theorem dark_move (n : ¬ b.Lit d.2.2) (n' : ¬ b.Lit d'.2.2)
    (g : Glow j d.2.2 d'.2.2) (g' : Glow j d'.2.2 d.2.2)
    (o : s.Open d.2.2 ↔ s.Open d'.2.2) : s.Also d d' := by
  have k {C job e y} : s.Entry d C job e y ↔ s.Entry d' C job e y :=
    iff_of_false (fun a => n a.lit) (fun a => n' a.lit)

  exact {
    lit := iff_of_false n n'
    open_slot := fun _ => o
    active := iff_of_false (fun a => n a.lit) (fun a => n' a.lit)
    hit := fun a => (n a.lit).elim
    node := fun a => (n a.lit).elim
    entry := k
    speaks := iff_of_false (fun a => n a.active.lit) (fun a => n' a.active.lit)
    admits := ⟨g.move o k, g'.move o.symm k.symm⟩ }

namespace Horn
variable (h : Horn j)
include h

theorem glow (k : Move j r d d') : Glow j d.2.2 d'.2.2 := by
  obtain ⟨p, p', a, a', t⟩ := k.touch
  rw [← a.cart, ← a'.cart]
  exact h.soft_near (h.band a.shutter) (h.band a'.shutter)
    (t.dx (h.r0 k)) (t.dy (h.r0 k))

theorem admits_move (sound : s.Sound) (k : Move j r d d')
    {l} (a : s.Admits d l) : s.Admits d' l :=
  (h.glow k).move (h.open_move k) ⟨h.entry_move sound k, h.entry_move sound k.symm⟩ a

theorem also (sound : s.Sound) (k : Move j s.x d d') : s.Also d d' where
  lit := by
    obtain ⟨_, _, a, a', -⟩ := k.touch
    exact iff_of_true a.lit a'.lit
  open_slot _ := h.open_move k
  active := ⟨h.active_move sound k, h.active_move sound k.symm⟩
  hit a := ⟨h.hit_move sound k a, h.hit_move sound k.symm (h.active_move sound k a)⟩
  node a u := ⟨h.node_move sound k a u,
    h.node_move sound k.symm (h.active_move sound k a) u⟩
  entry := ⟨h.entry_move sound k, h.entry_move sound k.symm⟩
  speaks := ⟨h.speaks_move sound k, h.speaks_move sound k.symm⟩
  admits := ⟨h.admits_move sound k, h.admits_move sound k.symm⟩

theorem day_rate (sound : s.Sound) : fog b ≤ s.x ∧ s.x ≤ 0.2*b.d := by
  constructor <;> karith [h.cheap_show sound, h.dp, h.upper sound]

end Horn

theorem fixed_beat (e : j.beat d = j.beat d') :
    ∃ n, High (fog b) n ∧ IntK (j.beat d' - j.beat d - n) :=
  ⟨0, .zero, by rw [e, sub_self, sub_zero]; exact .zero⟩

/-! ### Pose motion -/

/-- Following a broad pose across the aperture. -/
structure Parade (j : Jar b) (r : ℝ) (d : K → SeatPoint) (p : K → KV 4) : Prop where
  sample {t} : t ∈ delta → Sample b (d t) (p t)
  spatial {t t'} : t ∈ delta → t' ∈ delta → Touches b r (p t) (p t')

  arc : Arc p
  sky : Arc (Prod.fst ∘ d)
  pulse : ∃ f, Arc f ∧ Set.MapsTo f delta (disc (fog b) (f 0)) ∧
    ∀ t ∈ delta, IntK (j.beat (d t) - f t)
  rate : fog b ≤ r ∧ r ≤ 0.2*b.d

theorem Parade.move {D P} (g : Parade j r D P)
    {t t'} (ht : t ∈ delta) (ht' : t' ∈ delta) :
    Move j r (D t) (D t') := by
  obtain ⟨f, -, m, e⟩ := g.pulse
  rw [← disc_eq (m ht)] at m
  refine ⟨g.rate, ⟨_, _, g.sample ht, g.sample ht', g.spatial ht ht'⟩, _, m ht', ?_⟩
  rw [sub_sub_sub_comm]
  exact (e _ ht').sub (e _ ht)

/-- Mild additional control along a parade. -/
def Still (b : Book) (P : K → KV 4) :=
  Set.MapsTo P delta (disc (10^7*b.w) (P 0))

/-- Continuous booth along the parade. -/
structure Float (j : Jar b) (C : j.a.Cell) (d : K → SeatPoint) (p : K → KV 4) : Prop where
  seat {t} : t ∈ delta → Seat j C (d t) (p t)
  arc : Arc p
  still : Still b p
  sky : Arc (Prod.fst ∘ d)
  beat : Arc (j.beat ∘ d)

namespace Horn
variable (h : Horn j)
include h

theorem beat_arc (sound : s.Sound) {D P} (g : Parade j r D P)
    {t} (ht : t ∈ delta) (a : s.Active (D t) C job) : Arc (j.beat ∘ D) := by
  obtain ⟨f, b, m, e⟩ := g.pulse
  rw [← disc_eq (m ht)] at m
  refine ((b.sub (.const (f t))).add (.const (j.beat (D t)))).congr (fun u hu => ?_)
  symm
  apply sub_eq_iff_eq_add.mp
  apply h.pulse_motion sound a (High.mono (m hu) (by karith [h.cheap]))
  rw [sub_sub_sub_comm]
  exact (e _ hu).sub (e _ ht)

theorem float (sound : s.Sound) {D P} (g : Parade j r D P)
    (still : Still b P) {t} (ht : t ∈ delta) (a : s.Active (D t) C job) :
    ∃ P', Float j C D P' := by
  obtain ⟨z, f⟩ := h.recenter a (g.sample ht)
  refine ⟨_, ⟨?_, g.arc.add (.const z), ?_, g.sky, h.beat_arc sound g ht a⟩⟩
  · intro u hu
    exact f (g.sample hu) ((g.spatial ht hu).dy (by karith [g.rate, h.cheap]))
  · intro u hu
    show High _ _
    rw [add_sub_add_right_eq_sub]
    exact still hu

variable [G.Wx.SkyTheory]

theorem parade (sound : s.Sound) (w : Widths)
    (x : fog b ≤ w.x ∧ w.x ≤ 0.2*b.d)
    {D} (g : s.ZoomPose (w.scope b) D)
    {t} (ht : t ∈ delta) (l : b.Lit (D t).2.2) :
    ∃ P, Parade j w.x D P ∧ (10^7*b.w ≤ w.time → Still b P) := by

  obtain ⟨v, ξ, P, g, a, m, e⟩ := g
  rw [(e t ht).2.1] at l
  have pos : 0 ≤ w.x := by karith [x, h.cheap]
  obtain ⟨z, n⟩ := h.chill pos g ⟨t, ht, l⟩
  refine ⟨P, ⟨fun {u} hu => ⟨z u hu, (e u hu).2.1.symm⟩, ?_, g.arc,
    g.fair.arc.congr (fun u hu => (e u hu).1.symm), ⟨ξ, a,
    fun _ hu => High.mono (m hu) (h.day_rate sound).1, ?_⟩, x⟩, ?_⟩
  · intro u u' hu hu'
    rw [← box_eq (n hu)] at n
    exact ⟨n hu' 2, n hu' 3⟩
  · intro u hu
    obtain ⟨-, -, f⟩ := e u hu
    rw [sub_sub_eq_add_sub] at f
    unfold Jar.beat
    rw [dial_eq f]
    exact dial_int _
  · intro time u hu
    refine high_pi_iff.mpr (fun i => (n hu i).mono ?_)
    fin_cases i
    · exact time
    · exact time
    · change _ ≤ 2*b.d+_; karith [pos, h.rates]
    · change _ ≤ b.d+_; karith [pos, h.rates]

theorem day (sound : s.Sound) {D} (g : s.ZoomPose s.day D)
    {t} (ht : t ∈ delta) (l : b.Lit (D t).2.2) :
    ∃ P, Parade j s.x D P ∧ Still b P := by
  obtain ⟨P, k, f⟩ := h.parade sound s.widths (h.day_rate sound) g ht l
  exact ⟨P, k, f (show _ ≤ s.time by karith [h.lower sound, h.rates])⟩

omit [G.Wx.SkyTheory] in
theorem hazy_rate : fog b ≤ dust b ∧ dust b ≤ 0.2*b.d := by
  constructor <;> karith [h.cheap, h.rates]

theorem warm_field {sc} (k : sc ∈ G.Wx.warm b.yr) {v P}
    (g : G.Wx.Probe b.ann sc v P) (ξ)
    (l : ∃ t ∈ delta, b.Lit (b.ann.pocketChart (P t))) :
    Parade j b.blank (fun t => j.field (v t) ξ (P t)) P ∧ Still b P := by
  obtain ⟨z, m⟩ := h.frost.warm k g l
  refine ⟨⟨fun {u} hu => ⟨z u hu, rfl⟩, ?_, g.arc, g.fair.arc,
    ⟨_, .const (Aurora.dial ξ), fun _ _ => mem_disc_self,
      fun u _ => by rw [Jar.field, beat_ring, sub_self]; exact .zero⟩, ?_⟩, ?_⟩
  · intro u u' hu hu'
    rw [← box_eq (m hu)] at m
    exact ⟨m hu' 2, m hu' 3⟩
  · constructor <;> karith [h.rates, h.cheap]
  · intro u hu
    refine high_pi_iff.mpr (fun i => (m hu i).mono ?_)
    fin_cases i <;> simp [Weather.frost] <;> karith [h.rates]

theorem awake (sound : s.Sound) : s.Awake where
  posed w k _ _ _ _ _ _ _ pose ht ht' a := by
    obtain ⟨_, g, -⟩ := h.parade sound w k.x pose ht a.lit
    exact h.entry_move sound (g.move ht ht') a
  boxlet := by
    rintro d d' _ _ _ _ a e ⟨p, q, z, x, y, k⟩
    refine h.entry_move sound ⟨h.hazy_rate, ⟨p, q, ⟨z, x⟩, ⟨h.shutter_boxlet z k, y⟩,
      k.1.high ?_, k.2.high ?_⟩, fixed_beat e⟩ a <;> karith [h.rates]
  dust _ _ _ _ _ _ p q a e z x y m :=
    h.entry_move sound ⟨h.hazy_rate, ⟨p, q, ⟨z, x⟩, ⟨h.frost_lit z m, y⟩, m 2, m 3⟩, fixed_beat e⟩ a
end Horn

/-! ### Through sky slides -/

section
omit [Request] [Design] [Forecast]
open Rotate.Iso

theorem flight_iso v X : flight v X = (az (v 0) (v 1)).pos X := by
  rw [pos_az]
  ext i; fin_cases i <;> rfl

theorem flight_zero X : flight 0 X = X := by simp [flight_iso]

theorem flight_neg v X : flight (-v) (flight v X) = X := by
  rw [flight_iso, flight_iso, Pi.neg_apply, Pi.neg_apply, ← symm_az, pos_symm_pos]

end

namespace Horn
variable (h : Horn j)
include h

theorem yaw_shift d z :
    j.yaw (PixelSite.shift d z).1 d.2.2 = j.yaw d.1 d.2.2 := by
  simp [Jar.yaw, h.chi_slide, PixelSite.shift]

theorem lit_flight {X} (l : b.Lit X) v : b.Lit (flight v X) := by
  obtain ⟨p, t, rfl⟩ := l
  exact ⟨_, h.fly_shutter t v, h.fly_chart (h.band t) v⟩

theorem glow_flight v X : Glow j X (flight v X) := by
  intro hue g
  obtain ⟨p, m, rfl⟩ := h.soft_field g
  have m' : b.fly v p 2 ∈ G.Wx.field b.yr := by rwa [fly_depth]
  have z := h.bay (h.shelf m)
  rw [← h.fly_chart z]
  exact h.soft_near z (h.bay (h.shelf m'))
    (by rw [fly_depth, sub_self]; exact .zero) (by rw [fly_angle, sub_self]; exact .zero) _ g

theorem also_flight (sound : s.Sound) {v} (k : flight v d.2.2 = d'.2.2)
    (e : j.beat d = j.beat d') : s.Also d d' := by
  by_cases l : b.Lit d.2.2
  · obtain ⟨p, t, x⟩ := l
    have y : b.ann.pocketChart (b.fly v p) = d'.2.2 := by rw [h.fly_chart (h.band t), x, k]
    refine h.also sound ⟨h.day_rate sound, ⟨_, _, ⟨t, x⟩, ⟨h.fly_shutter t v, y⟩, ?_⟩, fixed_beat e⟩
    constructor <;> simp only [fly_depth, fly_angle, sub_self] <;> exact .zero
  have m : flight (-v) d'.2.2 = d.2.2 := by rw [← k, flight_neg]
  refine dark_move l (fun l' => l (m ▸ h.lit_flight l' (-v))) ?_ ?_ ?_
  · rw [← k]; exact h.glow_flight _ _
  · rw [← m]; exact h.glow_flight _ _
  · rw [← k]; exact h.open_flight ..

theorem beat_pulse (a : Sample b d p) :
    IntK (j.beat d - Screen.pulse j p d) := by
  rw [Jar.beat, dial_eq (h.pulse_int a.shutter a.cart)]
  exact dial_int _

variable [ArcTheory]

theorem near_test (sound : s.Sound) (a : Sample b d p)
    (k : High r (d'-d)) (hr : 10*b.d ≤ r) :
    let q := nudge b p (d'.2.2-d.2.2)
    let n := Screen.pulse j q d' - Screen.pulse j p d
    Sample b d' q ∧ Touches b s.x p q ∧
    High (r-10*b.w) (b.fly d'.1 q - b.fly d.1 p) ∧
    High (r-5*b.d) n ∧ IntK (j.beat d' - j.beat d - n) := by
  intro q
  dsimp only
  obtain ⟨t, y, z, g⟩ := h.pulse_move a.shutter a.cart k hr
  have f : Sample b d' q := ⟨t, y⟩
  have i : High r (d'.2.2-d.2.2) := k.snd.snd
  have m := (h.nudged (h.shore a.shutter) i (by karith [hr, h.rates])).close
  refine ⟨f, ⟨(m.apply 2).mono (by karith [hr, h.upper sound, h.rates]),
    (m.apply 3).mono (by karith [hr, h.upper sound, h.rates])⟩, z, g, ?_⟩
  rw [sub_sub_sub_comm]
  exact (h.beat_pulse f).sub (h.beat_pulse a)

theorem also_small (sound : s.Sound) (l : b.Lit d.2.2)
    (k : High (10*b.d) (d'-d)) : s.Also d d' := by
  obtain ⟨p, t, x⟩ := l
  have a : Sample b d p := ⟨t, x⟩
  obtain ⟨f, m, -, g, e⟩ := h.near_test sound a k le_rfl
  exact h.also sound ⟨h.day_rate sound, ⟨_, _, a, f, m⟩, _, g.mono
    (by karith [h.cheap, h.rates]), e⟩

theorem glow_small {X Y} (k : High (10*b.d) (Y-X)) : Glow j X Y := by
  intro hue g
  obtain ⟨p, f, rfl⟩ := h.soft_field g
  have n := h.nudged (h.shelf f) k (by karith [h.rates])
  simpa [n.chart] using h.soft_near (h.bay (h.shelf f)) (h.bay n.shallow)
    ((n.close.apply 2).mono (by karith [h.rates]))
    ((n.close.apply 3).mono (by karith [h.rates])) _ g

theorem also_tiny (sound : s.Sound) (k : High (10*b.d) (d'-d)) :
    s.Also d d' := by
  by_cases l : b.Lit d.2.2
  · exact h.also_small sound l k
  have i : High (10*b.d) (d'.2.2-d.2.2) := k.snd.snd
  exact dark_move l
    (fun g => l (h.light g (i.sub_symm.mono (by karith [h.dp]))))
    (h.glow_small i) (h.glow_small i.sub_symm)
    (h.open_level ((Geo.Spring.level_high h.regular i).mono (by karith [h.rates])))

theorem sturdy [G.Wx.SkyTheory] (sound : s.Sound) : s.Sturdy where
  flight := fun _ _ _ => h.also_flight sound
  shift d z := by
    have e := h.yaw_shift d z
    refine ⟨e, h.also_flight sound (flight_zero _) ?_⟩
    rw [Jar.beat, Jar.beat, ← e]
    rfl
  pose _ _ _ p ht ht' l := by
    obtain ⟨_, g, -⟩ := h.day sound p ht l
    exact h.also sound (g.move ht ht')
  small _ _ l k := h.also_small sound l (k.mono (by karith [h.dp]))
  wide _ _ l k := h.also_small sound l (k.mono (by karith [h.dp, h.top]))
  tiny _ a m l := h.tiny_pose sound l a (fun _ ht =>
    High.mono (m ht) (by karith [h.dp, h.top]))

theorem usher [G.Wx.SkyTheory] : j.Usher where
  geometry := h.geometry
  lobby _ := h.lobby
  sturdy _ := h.sturdy
  porch _ sound := h.porch sound
  screened _ _ := h.screened
  soft _ _ g v := h.soft_on (h.glow_flight v _ _ g).1

end Horn

/-! ### Fine movements of the booth -/

/-- A choice of seats through an active slot. -/
structure Spot (s : Show j) (C : j.a.Cell) (job : Job b.page)
    (d : K → SeatPoint) (p : K → KV 4) : Prop extends Float j C d p where
  active {t} : t ∈ delta → s.Active (d t) C job

/-- Coordinates to evaluate fees in. -/
def pair (j : Jar b) (d : SeatPoint) (p) :=
  (j.beat d, b.fly d.1 p)

theorem Seat.pair_mem (w : Seat j C d p) :
    pair j d p ∈ Set.univ ×ˢ j.a.window C :=
  ⟨trivial, win_fly w.win _⟩

theorem Spot.pair_arc {D P} (g : Spot s C job D P) :
    Arc (fun t => pair j (D t) (P t)) :=
  g.beat.pair (Screen.fly_arc b g.arc g.sky)

namespace Horn
variable (h : Horn j)
include h

theorem spot (sound : s.Sound) {D P} (g : Parade j r D P) (still : Still b P)
    {t} (ht : t ∈ delta) (a : s.Active (D t) C job) :
    ∃ P', Spot s C job D P' := by
  obtain ⟨_, f⟩ := h.float sound g still ht a
  exact ⟨_, f, fun hu => h.active_move sound (g.move ht hu) a⟩

theorem constant (a : s.Active d C job) :
    ∃ P, Spot s C job (fun _ => d) P := by
  obtain ⟨p, w⟩ := h.seat a
  exact ⟨_, ⟨fun _ => w, .const p, fun _ _ => mem_disc_self, .const _, .const _⟩, fun _ => a⟩

omit h in
private theorem recenterStill (P) {q} (k : Set.MapsTo P delta (disc (10^7*b.w) q)) :
    Still b P := by rwa [Still, disc_eq (k zero_mem_delta)]

theorem chi_post {P v} (x : Arc P) (m : Still b P) (y : Arc v) :
    Arc (fun t => j.a.lamp.χ (b.fly (v t) (P t))) := by
  simp only [h.chi_slide, div_eq_mul_inv]
  exact (h.chi_arc x (fun _ ht => High.mono (m ht) (by karith [h.wp]))).add
    ((Arc.const _).mul (((y.apply 0).mul (.const _)).mul (.const _)))

variable [ArcTheory]

theorem spot_shift (sound : s.Sound) {D D' P}
    (g : Spot s C job D P) (a : Arc (D' - D))
    (m : ∀ t ∈ delta, High (snow b) (D' t - D t)) :
    ∃ P', Spot s C job D' P' ∧
      ∀ t ∈ delta, High (snow b / 2) (pair j (D' t) (P' t) - pair j (D t) (P t)) := by
  let u t := (D' t).2.2 - (D t).2.2
  let P' t := nudge b (P t) (u t)
  have k (t) (ht : t ∈ delta) : High (snow b) (u t) := (m t ht).snd.snd

  have z := h.shore (g.seat zero_mem_delta).shutter
  have p : Arc P' := h.nudge_arc z g.arc
    (fun _ ht => High.mono (g.still ht) (by karith [h.wp]))
    a.snd.snd (fun t ht => (k t ht).mono (by karith [h.top, h.rates]))
  have still : Still b P' := by
    refine recenterStill _ (q := P 0) (fun t ht => ?_)
    show High _ _
    rw [← sub_add_sub_cancel _ (P t)]
    have n := h.nudged (h.shore (g.seat ht).shutter) (k t ht) (by karith [h.top, h.rates])
    exact (n.close.mono (by karith [h.top, h.rates])).add (g.still ht)
  have sky : Arc (Prod.fst ∘ D') :=
    (a.fst.add g.sky).congr (fun t _ => sub_add_cancel _ _)
  let n t := Screen.pulse j (P' t) (D' t) - Screen.pulse j (P t) (D t)
  have pulse : Arc n := by
    simp only [n, Screen.pulse, add_sub_add_comm]
    exact a.snd.fst.add ((h.chi_post p still sky).sub (h.chi_post g.arc g.still g.sky))
  have near : 10*b.d ≤ snow b := by karith [h.dp, h.top]
  have test (t) (ht : t ∈ delta) :
      Seat j C (D' t) (P' t) ∧ j.beat (D' t) - j.beat (D t) = n t ∧
      High (snow b / 2) (pair j (D' t) (P' t) - pair j (D t) (P t)) := by

    have w := g.seat ht
    obtain ⟨f, bump, y, v, r⟩ := h.near_test sound w.toSample (m t ht) near
    have e := h.pulse_motion sound (g.active ht) (v.mono (by karith [near, h.dp])) r
    refine ⟨⟨f, bump.win (by karith [h.cheap_show sound]) w.win⟩, e, .pair ?_
      (y.mono (by karith [near, h.rates]))⟩
    dsimp only [pair]
    rw [e]
    exact v.mono (by karith [near])
  exact ⟨P', ⟨⟨fun ht => (test _ ht).1, p, still, sky,
    (pulse.add g.beat).congr fun t ht => (sub_eq_iff_eq_add.mp (test t ht).2.1).symm⟩,
    fun ht => (h.also_tiny sound ((m _ ht).mono near)).active.mp (g.active ht)⟩,
    fun t ht => (test t ht).2.2⟩

end Horn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Prelude
