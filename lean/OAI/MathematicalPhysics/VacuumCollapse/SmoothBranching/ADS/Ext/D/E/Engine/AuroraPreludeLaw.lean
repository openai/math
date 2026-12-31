module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraShift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Prelude.Wage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.AuroraEntryTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.QuayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Law
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.EEngineVoucherChest
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# The raw desk for the EH slot ceremony

The two parts of the slot wage are brought together here, including
the weather-motion certificate for the raw transition part, used
also to compare dyes along day poses. We get the aperture geometry and
then the fanfare in order: the wharf Scene supplies raw weather
certificates, and we apply them to the particular slot tickets.
For ADS `dann`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
namespace Aurora.Prelude
open scoped KArith

open ZoomCalc T.Glide Place Weather Geo G G.Head
open scoped Classical

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b} {s : Show j}

/-! ### Recipe -/

open scoped ComplexConjugate G.BandPrice

abbrev dustBill (b : Book) := b.d * c 8
abbrev fare (b : Book) := b.d * c 9
abbrev chair (b : Book) := b.d * c 10

/-- Data brought over from raw transition. Small dye changes along very late
probes; the poses certificate is through all day poses in *valid* shows. -/
structure Desk [Size] (j : Jar b) : Prop where
  register : j.g.Register b.f
  rate (h t) : j.toll h t < dustBill b
  hue {d : SeatPoint} {g} : j.g.StreamRange b.f g → (∀ h, g h ≠ 0 → j.soft d.2.2 h) →
    Hol (fun e => j.dyeG e g) (disc (snow b) d)
  ratio {s : Show j} {d d'} : s.Valid → s.ZoomPose s.day d → s.ZoomPose s.day d' →
    (∀ t ∈ delta, d' t ∈ disc (snow b) (d t)) →
    ∃ Q : K → G.Lyre.Mode b.page K, Arc Q ∧ ∀ t ∈ delta,
      Price (chair b) (Q t) ∧ ∀ g : G.Head.Score b.page K, g.Keys →
        (∀ h, g h ≠ 0 → j.soft (d t).2.2 h) →
        j.dyeG (d t) g * conj (j.dyeG (d' t) g) = waveZ g.rawClock (Q t)

/-- Desk engaged and occupying the seats. -/
structure Clockwork [Size] [Socket] (j : Jar b) : Prop extends Horn j, Desk j where
  locator : j.Locator
  fanfare : j.Fanfare

theorem hall_field (r : Screen j) {x} (hx : x ∈ Wx.hall b.yr b.ann) :
    ∃ p, p 2 ∈ Wx.field b.yr ∧ b.ann.pocketChart p = x := by
  obtain ⟨q, hq, rfl, -⟩ := hx.1
  have l : |b.ann.unpocket q 2| ≤ (4+1) * b.yr.nextDial.W := by
    have v := hx.2 1 one_pos
    rw [Ann.level, r.regular.pitch_chart hq, map_one] at v
    exact v
  have p : 0 < b.yr.nextDial.W := mon_pos _
  have c4 : (4 : K) ≤ (c 42 : K) := Nat.ofNat_le_cast.mpr (by eprice [])
  have y := mul_le_mul_of_nonneg_right c4 p.le
  exact ⟨b.ann.unpocket q, Fuzzy.of_le (by unfold Dial.Hdiam; karith [y, l]),
    by rw [Ann.pocketChart, Function.comp_apply, r.regular.pocket_unpocket]⟩

theorem valid_width (hf : 0 < b.f) (hs : s.Valid) : 0.9 * b.band ≤ s.x := by
  obtain ⟨e, t⟩ := hs.timed
  rw [t.x]
  refine le_trans ?_ ((dayX_strict hf).monotone t.age.range.1)
  eprice [hf]

def vista (d : SeatPoint) : KV 3 × KV 4 := (d.1, d.2.2)

theorem outdoor {d} (p : s.ZoomPose s.day d) :
    vista ∘ d ∈ Wx.venue b.yr b.ann s.time s.x := by
  obtain ⟨v, ξ, q, m, -, -, e⟩ := p
  change Wx.Trip b.ann s.day (fun t => (d t).1) (fun t => (d t).2.2)
  refine ⟨q, ⟨?_, m.arc, m.zone, m.move⟩, fun t ht => (e t ht).2.1⟩
  exact
    { arc := m.fair.arc.congr fun t ht => (e t ht).1.symm
      time := by
        intro t ht
        rw [(e t ht).1, (e _ zero_mem_delta).1]
        exact m.fair.time ht
      axis := by
        intro t ht
        rw [(e t ht).1, (e _ zero_mem_delta).1]
        exact m.fair.axis ht
      pass := by
        intro t ht
        rw [(e t ht).1, (e _ zero_mem_delta).1]
        exact m.fair.pass ht }

omit [Request] [Design] [Forecast] in
theorem vista_mem {d d' : SeatPoint} {r} (h : d' ∈ disc r d) :
    vista d' ∈ disc r (vista d) := High.pair (High.fst h) (High.snd h |>.snd)

omit [Zoom] in
theorem rates {f : ℝ} {m : Menu} (hf : 0 < f) (k : G.Band m) :
    f * k.grid < f * db m * c 8 ∧ f * k.cap < f * db m * c 8 ∧
    f * k.pulse < f * db m * c 8 ∧ f * k.gap * 256.99 < f * db m * c 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> eprice [hf]

section construction
open Elastic Elastic.Symbol

variable [Touch.Battery] [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot] [Camera]

abbrev book (i : Issue) := Book.openSet i.y i.h

structure Supplied (i : Issue) (z r) (j : Jar (book i)) : Prop extends Guide i z r j where
  screen : Screen j
  supplied {s : Show j} : s.Valid → ∃ g : Wharf i, g.Valid ∧ g.T = s.time ∧ g.B = s.x

namespace Supplied

variable {i : Issue} {z : Slip} {r : Oracle} {j : Jar (book i)}
variable (h : Supplied i z r j)
include h

theorem patch (g : Wharf i) (x k) :
    x ∈ g.yard.patch k ↔ j.soft x k :=
  (and_iff_right (.inl rfl)).trans (h.soft x k g.e).symm

theorem shiny (g : Wharf i) (x k st) (e : g.gleam = gleam st) :
    g.yard.Shiny k x ↔ j.hard st x k := by
  erw [h.hard, ← e]
  exact ⟨fun p a h₁ h₂ => p a ⟨h₁, h₂⟩, fun p a ha => p a ha.1 ha.2⟩

theorem quay : ∃ g : Wharf i, g.Valid := by
  obtain ⟨g, v, -⟩ := h.supplied ((Age.idle_valid _).showing (b := book i) (by eprice [(book i).yr.pos]) j)
  exact ⟨g, v⟩

theorem dye (g : Wharf i) (d a) :
    j.dyeG d a = g.dyeG d.1 d.2.2 a := by
  rw [Jar.dyeG, h.roll]
  rfl

variable [Size] [Quay]

theorem desk [Pen.Press] [Heads] : Desk j where
  register := by
    rw [h.roll]
    exact h.credible.receipt.well.register
  rate k t := by
    obtain ⟨_, _, a, b⟩ := rates (f := i.y.f) (m := i.menu) (by eprice [i.y.pos]) k.band
    by_cases n : t = dims.stamp
    · rw [n, h.stamp]
      exact a
    · rw [h.toll k n]
      exact b
  hue {d a} ok light := by
    rw [h.roll] at ok
    obtain ⟨g, v⟩ := h.quay
    have reg := v.scene.tiny d.1 d.2.2 a ok.hard ok.mask (fun k n => (h.patch ..).2 (light k n))
    simp only [h.dye g]
    intro D u m
    apply reg (u.fst.pair u.snd.snd)
    intro t ht
    apply High.mono (vista_mem (m ht))
    change _ ≤ i.y.f * db i.menu * c 13.02
    eprice [i.y.pos]
  ratio {s d d'} ok p q near := by
    obtain ⟨g, v, t, bx⟩ := h.supplied ok
    have lift {f} (w : s.ZoomPose s.day f) : vista ∘ f ∈ g.yard.poses := by
      change _ ∈ Wx.venue i.y i.ann g.T g.B
      rw [t, bx]
      exact outdoor w
    have m : ∀ t ∈ delta, vista (d' t) ∈ disc g.yard.skin.cost (vista (d t)) := by
      intro t ht
      apply High.mono (vista_mem (near t ht))
      change i.y.f * (db i.menu * c 11.9) ≤ i.y.f * db i.menu * c 13.02
      eprice [i.y.pos]
    obtain ⟨Q, arc, R⟩ := v.scene.ratio (lift p) (lift q) m
    refine ⟨Q, arc, fun t ht => ⟨?_, fun a k light => ?_⟩⟩
    · change Price (i.y.f * db i.menu * c 10) _
      rw [mul_assoc]
      exact (R t ht).1
    · rw [h.dye g, h.dye g]
      exact (R t ht).2.2 a k (fun k n => (h.patch ..).2 (light k n))

variable [Lyre.Theory] [G.Calendar]

theorem lamp : LampPost j := by
  obtain ⟨g, v⟩ := h.quay
  have shelter := v.scene.shelter
  have stage := v.festival.stage
  constructor
  · intro x k e
    exact hall_field h.screen (stage.patch shelter k ((h.patch ..).2 e))
  · intro x k e
    obtain ⟨p, R, B, F, S⟩ := v.scene.proper.setting
    rw [h.roll]
    exact (Lyre.Theory.furnish R B F S).pad k ((h.patch ..).2 e).2.2
  · intro p p' a b h2 h3 x x' k e
    have near (st : Stage) : j.soft x' k ∧ (j.hard st x k → j.hard st x' k) := by
      let w := { g with gleam := gleam st }
      erw [← h.shiny w _ _ _ rfl, ← h.shiny w _ _ _ rfl, ← h.patch w]
      obtain ⟨b, r⟩ := stage.box (j := w.yard) shelter p a p' b h2.price h3.price (.inl h2) k
      have l := (h.patch w _ _).2 e
      exact ⟨b.mp l, (r l).mp⟩
    exact ⟨(near .idle).1, fun st => (near st).2⟩

theorem horn : Horn j := by
  obtain ⟨_, _, a⟩ := h.sprite
  exact ⟨h.screen, h.lamp, a.toVenue, a.toBells, a.tariff, a.meter, a.view,
    fun w => a.receipt w, fun w => a.gap w, fun w o => (a.change w o).timer⟩

theorem clockwork [Pen.Press] [Heads] [Socket] [EntryTheory] [ArcTheory] [Wx.SkyTheory]
    (l : j.Locator) : Clockwork j :=
  ⟨h.horn, h.desk, l, EntryTheory.fanfare h.toGuide h.horn.usher⟩

end Supplied
end construction

variable [Size] [Socket] {l : Ticket b.page} {d : SeatPoint}

/-! ### Admission and tiny movement -/

namespace Clockwork
variable (h : Clockwork j)
include h

theorem lattice (v : s.Valid) {l d} (ok : s.Admits d l) : CartInt l :=
  (h.fanfare.presence v.sound).lattice ok

theorem range (sound : s.Sound) (ok : s.Admits d l) : j.g.StreamRange b.f l.2 :=
  ((h.fanfare.presence sound).glow ok).2

variable [Place.Wire] [ArcTheory] [ElemTheory] [Wx.SkyTheory]

theorem glitter (sound : s.Sound) : s.Glitter where
  pose _ lit _ a m :=
    h.tiny_pose sound lit a (fun _ ht => High.mono (m ht) (by karith [h.rates]))
  dye _ _ _ ok _ a m := (h.glitterE sound ok a m).mul (h.hue (h.range sound ok) ok.light.soft a m)
  raw _ _ _ _ _ _ e p := h.raw sound e p

theorem veil (sound : s.Sound) : s.Veil :=
  fun _ _ a m lit ok => (h.glitter sound).dye lit ok a (fun _ ht =>
    High.mono (m ht) (by change snow b ≤ _; karith [h.top, h.rates]))

theorem admits (v : s.Valid) : s.Admission := h.fanfare.admission v.sound (h.veil v.sound)

theorem canvas (v : s.Valid) : s.canvas.Valid := (h.admits v).payable.canvas

theorem unit (v : s.Valid) (ok : s.Admits d l) :
    conj (s.dye d l) * s.dye d l = 1 :=
  (h.admits v).payable.unit ok

theorem vivid (v : s.Valid) (ok : s.Admits d l) : j.dyeG d l.2 ≠ 0 := by
  intro e
  have m := h.unit v ok
  rw [Show.dye, e, mul_zero, mul_zero] at m
  exact zero_ne_one m

end Clockwork

/-! ### The stationary day -/

omit [Size] [Socket] in
theorem dye_zero (s : Show j) d : s.dye d 0 = 1 := by
  change s.dyeE d 0 * j.dyeG d 0 = 1
  have t := j.g.stream_zero (flight d.1 d.2.2)
  have z (k) : (0 : Head.Score b.page K).hard k = 0 := rfl
  simp [Roll.stream, Head.Score.allHard, z] at t
  simp [dyeE_zero, Jar.dyeG, z, t]

omit [Size] [Socket] in
theorem scan {D} (p : s.ZoomPose s.day D) : s.motion D ∈ s.canvas.scans :=
  .inl ⟨D, ⟨_, rfl, p⟩, rfl⟩

namespace Clockwork
variable (h : Clockwork j)
include h

theorem seated (ok : s.Admits d l) (ne : l ≠ 0) :
    s.ZoomPose s.day (fun _ => d) := by
  have : ∃ p, p 2 ∈ Wx.field b.yr ∧ b.ann.pocketChart p = d.2.2 := by
    by_cases E : l.1 ≠ 0
    · obtain ⟨_, _, _, a⟩ := ok.entry E
      obtain ⟨p, q, e⟩ := a.lit
      exact ⟨p, Dawn.field_zone q, e⟩
    · have g : ∃ k, l.2 k ≠ 0 := by
        by_contra! g
        exact ne (Prod.ext (not_ne_iff.mp E) (funext g))
      obtain ⟨k, n⟩ := g
      exact h.soft_field (ok.light.soft k n)
  obtain ⟨p, z, e⟩ := this
  exact ⟨fun _ => d.1, fun _ => d.2.1 + j.yaw d.1 d.2.2, fun _ => p,
    ⟨.const _, .const _, z, fun _ _ _ => by simp [High.zero]⟩,
    .const _, fun _ _ => mem_disc_self,
    fun _ _ => ⟨rfl, e.symm, by simp [IntK.zero]⟩⟩

theorem dye_add [Place.Wire] [ArcTheory] [ElemTheory] [Wx.SkyTheory]
    (v : s.Valid) (ok : s.Admits d l) {l'} (ok' : s.Admits d l') :
    s.dye d (l+l') = s.dye d l * s.dye d l' := by
  by_cases n : l = 0
  · rw [n, zero_add, dye_zero, one_mul]
  exact (h.canvas v).dye (scan (h.seated ok n)) 0 zero_mem_delta
    (h.lattice v ok) (h.lattice v ok') ok ok'

/-! ### Correction by one functional -/

theorem fees :
    0 < b.i 2 ∧ b.i 2 < b.d ∧ b.d < dustBill b ∧
    dustBill b < fare b ∧ 4 * fare b < chair b ∧
    fare b ≤ snow b / 8 := by
  have v := h.tariff.f
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> eprice [v]

theorem digit (v : s.Valid) (ok : s.Admits d l) :
    Price (-dustBill b) l.2.rawClock := by
  have e := h.range v.sound ok
  apply price_pi_iff.mpr
  intro i
  unfold Head.Score.rawClock
  cases (G.dial _).symm i with
  | inr => exact Price.zero
  | inl t =>
    obtain ⟨k, p⟩ := t
    obtain ⟨a, m, -⟩ := Prelude.rates h.tariff.f k.band
    cases p with
    | mask => exact (e.mask k).2.mono (neg_le_neg m.le)
    | knot p i => exact ((e.hard k).knot_price h.register p i).mono (by karith [h.fees])
    | tick p i => exact ((e.hard k).tick_price h.register p i).mono (neg_le_neg a.le)

variable [Place.Wire] [ArcTheory] [ElemTheory] [Wx.SkyTheory]
variable (v : s.Valid) {u : KV 4} (hu : Price (tiny j) u)
include v hu

/-- It suffices that the correction match the ratio on admissions at the
unshifted seat. The back-shifted samples in fact have the same admissions. -/
theorem day_edit {d} (p : s.ZoomPose s.day d) (l : Ticket b.page) :
    ∃ c : K → KC, Arc c ∧ ∀ t ∈ delta, s.Admits (d t) l →
      s.dye (d t) l * conj (s.dye (PixelSite.slide u (d t)) l) = c t := by
  by_cases e : ∃ t ∈ delta, s.Admits (d t) l
  swap
  · exact ⟨_, Arc.const 0, fun t ht o => (e ⟨t, ht, o⟩).elim⟩
  obtain ⟨t, ht, o⟩ := e
  obtain ⟨Q, a, w⟩ := h.ratio v p (h.shift_pose hu v.sound p) (fun _ _ => h.slide_high hu _)
  have wave : Arc (fun z => waveZ l.2.rawClock (Q z)) := by
    apply (a.linear (pairZLinear l.2.rawClock)).wave
    have r {z} (hz : z ∈ delta) : Price 0 (pairZ l.2.rawClock (Q z)) :=
      ((h.digit v o).pairZ (w z hz).1).mono (by karith [h.fees])
    exact fun _ hz => (r hz).sub (r zero_mem_delta)
  refine ⟨_, (h.dayE hu v.sound p ht o).mul wave, fun z hz ok => ?_⟩
  rw [Show.dye, Show.dye, map_mul, mul_mul_mul_comm]
  exact congrArg (_ * ·) ((w z hz).2 _ (h.range v.sound ok).keys ok.light.soft)

def extendScore (m : Menu) : Ticket m →ₗ[K] Lyre.Mode m K where
  toFun l := l.2.rawClock
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, Head.Score.rawClock]
    rcases (G.dial _).symm i with ⟨k, p⟩|_
    · cases p <;> rfl
    · exact (zero_add _).symm
  map_smul' t x := by
    funext i
    simp only [Pi.smul_apply, Head.Score.rawClock]
    rcases (G.dial _).symm i with ⟨k, p⟩|_
    · cases p <;> rfl
    · exact (smul_zero _).symm

theorem edit (d : SeatPoint) :
    ∃ L : Ticket b.page →ₗ[K] K, ∀ l, s.Admits d l →
      High (fare b) (L l) ∧
        s.dye d l * conj (s.dye (PixelSite.slide u d) l) = KC.phase (L l) := by
  by_cases p : s.ZoomPose s.day (fun _ => d)
  swap
  · refine ⟨0, fun l ok => ?_⟩
    have n : l = 0 := by_contra fun n => p (h.seated ok n)
    rw [n, map_zero, dye_zero, dye_zero, map_one, one_mul, KC.phase_zero]
    exact ⟨.zero, rfl⟩
  obtain ⟨Q, -, w⟩ := h.ratio v p (h.shift_pose hu v.sound p) (fun _ _ => h.slide_high hu _)
  obtain ⟨q, g⟩ := w 0 zero_mem_delta
  obtain ⟨L, e⟩ := h.constant_ratio v.sound (h.slide_high hu d)
  refine ⟨L.comp (.fst _ _ _) + (2*K.pi) • (pairZLinear (Q 0)).comp (extendScore _),
    fun l ok => ?_⟩
  let E := L l.1
  let R := pairZ (Q 0) l.2.rawClock
  change High _ (E + 2*K.pi*R) ∧ _ = KC.phase (E + 2*K.pi*R)
  obtain ⟨ep, ed⟩ := e l ok
  constructor
  · have c : Price 0 (2*K.pi) := by
      have f := Price.real (2 * Real.pi)
      rw [map_mul, map_ofNat] at f
      exact f
    exact (ep.mono (by karith [h.fees])).add
      ((c.mul (q.pairZ (h.digit v ok))).high (by karith [h.fees]))
  · rw [Show.dye, Show.dye, map_mul, mul_mul_mul_comm, KC.phase_add]
    apply congrArg₂ (·*·)
    · rw [ed, mul_assoc, mul_comm (s.dyeE ..), unitE, mul_one]
    · exact (g _ (h.range v.sound ok).keys ok.light.soft).trans
        (congrArg KC.wave (pairZ_comm ..))

end Clockwork

/-! ### Price on the correction through a scan

For fixed-setting scans the labels vary affinely in an integral
parameter. Two distinct samples where the correction is needed
suffice to bound its slope: on these samples we have admissible
labels, thus good prices for the correcting phase itself. This
avoids having to assume some digit bound throughout the scan.
-/

section cost
omit [Request] [Design] [Forecast] [Size] [Socket]

theorem rail_phase [ElemTheory] (r : E.Rail) (a : K) {b : K} {v : ℝ}
    (h : Price v b) (s : r.wage < v) :
    r.ok (fun t => KC.phase (a+t*b)) := by
  let F := fun x : K => KC.phase (a+x)
  have u : Arc F := by
    apply ((.const a : Arc _).add Arc.id).phase
    simpa using (fun _ ht => (show High 0 _ from ht).price : ∀ t ∈ delta, Price 0 t)
  have get {f : K → K} (g : Arc f) : r.ok (fun t => KC.ofK (f (t*b))) := by
    intro p
    obtain ⟨P, k⟩ := g (-r.wage+v) (by linarith only [s]) p
    let Q := P.comp (Polynomial.X * Polynomial.C b)
    refine ⟨Q.map (algebraMap K KC), fun t ht => ?_⟩
    change Price p (_ - Polynomial.eval (algebraMap K KC t) _)
    rw [Polynomial.eval_map_apply]
    simp only [Q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    rw [show algebraMap K KC _ = KC.ofK _ from rfl, ← KC.ofK_sub, price_ofK_iff]
    exact k _ ((r.bound ht).mul h)
  exact ((get u.1).add ((get u.2).mul (Trolley.const KC.I))).congr (fun _ _ => KC.re_add_im _)

theorem slow_phase [ElemTheory] (a : K) {b : K} {v w : ℝ} (h : Price v b) (s : w < v) :
    Slow w (fun t => KC.phase (a+t*b)) := by
  refine Slow.of_hol ?_
  intro f g m
  apply ((.const a : Arc _).add (g.mul (.const b))).phase
  intro t ht
  rw [add_sub_add_left_eq_sub, ← sub_mul]
  have d := (mem_disc.mp (m ht)).sub (mem_disc.mp (m zero_mem_delta))
  rw [sub_zero, sub_zero] at d
  exact (d.price.mul h).mono (by linarith only [s])

theorem waiver {w : Wash} {a b : K} {v : ℝ} (int : ∀ t ∈ w.set, IntK t)
    (phase : Price v b → w.ok (fun t => KC.phase (a+t*b))) :
    ∃ c, w.ok c ∧ ∀ t ∈ w.set, High v (a+t*b) → KC.phase (a+t*b) = c t := by
  let good t := t ∈ w.set ∧ High v (a+t*b)
  by_cases fee : Price v b
  · exact ⟨_, phase fee, fun _ _ _ => rfl⟩
  by_cases e : ∃ t, good t
  swap
  · exact ⟨_, Wash.ok.const 0, fun t ht h => (e ⟨t, ht, h⟩).elim⟩
  obtain ⟨u, hu, g⟩ := e
  refine ⟨_, Wash.ok.const (KC.phase (a+u*b)), fun t ht h => ?_⟩
  by_cases n : t = u
  · rw [n]
  have p := h.sub g
  rw [add_sub_add_left_eq_sub, ← sub_mul] at p
  have k := sub_ne_zero.mpr n
  have g := p.price.div (Roll.low_int ((int _ ht).sub (int _ hu)) k)
  rw [sub_zero, mul_div_cancel_left₀ _ k] at g
  exact (fee g).elim

end cost

/-! ### Varying one tag -/

section tag
omit [Size] [Socket]
variable {m : Menu}

theorem fuse_affine (f : Fuse m) (l : Ticket m) (t : K) :
    f.shift t l = l + t • (f.shift 1 l - l) := by
  have h (job) (y : Chit m K) :
      Chit.bump f.date .head (f.bump t job) y =
        t • Chit.bump f.date .head (f.bump 1 job) y := by
    funext i
    simp only [Chit.bump, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply]
    cases tagAt f.date i with
    | none => exact (smul_zero t).symm
    | some tag =>
      change f.bump t job tag * _ = t * (f.bump 1 job tag * _)
      unfold Fuse.bump
      split
      · rw [one_mul]
      · rw [zero_mul, mul_zero]
  have sh (y : Slate m K) :
      rect (Slate.shift f.date .head (f.bump t) y - y) =
        t • rect (Slate.shift f.date .head (f.bump 1) y - y) := by
    rw [←map_smul]
    apply congrArg
    funext r
    change y r + r.cap (Chit.bump _ _ _ _) - y r =
      t • (y r + r.cap (Chit.bump _ _ _ _) - y r)
    rw [add_sub_cancel_left, add_sub_cancel_left, h, Ray.cap_smul]
  rw [Fuse.shift, Fuse.shift, Code.shift_apply, Code.shift_apply]
  apply Prod.ext
  · apply Prod.ext
    all_goals simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst,
      Prod.snd_add, Prod.snd_sub, Prod.smul_snd, add_sub_cancel_left]
    all_goals rw [sh]
  · simp

def fuse_equiv [Place.Wire] (f : Fuse m) (t : K) : Ticket m ≃ₗ[K] Ticket m where
  __ := (Code.shift f.date .head (f.bump t)).prodMap LinearMap.id
  invFun := f.shift (-t)
  left_inv l := by
    change f.shift (-t) (f.shift t l) = l
    rw [← f.shift_add, neg_add_cancel, f.shift_zero]
  right_inv l := by
    change f.shift t (f.shift (-t) l) = l
    rw [← f.shift_add, add_neg_cancel, f.shift_zero]

theorem fuse_valid [Place.Wire] (f : Fuse b.page) (hf : f.Ready s) (d) :
    (f.scan s d).Valid where
  rev _ := ⟨fuse_equiv _ _, rfl⟩
  lat ht l := by
    have i := hf.int ht
    refine ⟨fun k => ?_, f.int_shift i⟩
    have e := f.int_shift i.neg (show CartInt (f.shift _ l) from k)
    rwa [← f.shift_add, neg_add_cancel, f.shift_zero] at e

end tag

/-! ### Safety and closing -/

namespace Clockwork

variable [Place.Wire] [ArcTheory] [ElemTheory] [Wx.SkyTheory]
variable (h : Clockwork j) (v : s.Valid)
include h v

section slip
variable {u : KV 4} (hu : Price (tiny j) u)
include hu

/-- Match two scans with identical extraneous factors (the
shear cost, if any). -/
theorem safe {P P' : Scan b.page} {A} (g : P.Valid) (e : P' ∈ A)
    (wash : P'.wash = P.wash) (turn : P'.turn = P.turn)
    (path : ∀ t, P'.path t = PixelSite.slide u (P.path t))
    (fees : ∀ t l, ∃ w : KC,
      P.dye t l = w * s.dye (P.path t) (P.turn t l) ∧
      P'.dye t l = w * s.dye (P'.path t) (P'.turn t l))
    (corr : ∀ l, ∃ c, P.wash.ok c ∧ ∀ t ∈ P.wash.set,
      s.Admits (P.path t) (P.turn t l) →
      s.dye (P.path t) (P.turn t l) *
        conj (s.dye (PixelSite.slide u (P.path t)) (P.turn t l)) = c t) :
    (Hop.slide u).Safe s.Admits P A := by
  intro l L
  obtain ⟨c, H, W⟩ := corr l
  refine ⟨P', e, wash, c, H, ?_⟩
  intro t ht f support
  obtain ⟨_, m, n⟩ := fees t l
  change P.dye t l * (1 * f (PixelSite.slide u (P.path t)) (P.turn t l)) = _
  rw [m, n, path, turn, one_mul]
  by_cases z : f (PixelSite.slide u (P.path t)) (P.turn t l) = 0
  · rw [z, mul_zero, mul_zero, mul_zero]
  have ok := support _ _ ((g.lat ht l).2 L) z
  rw [←mul_assoc (c t), mul_left_comm (c t),
      ← W t ht ((h.also_slide hu v.sound _).admits.mpr ok),
      mul_assoc (s.dye ..), h.unit v ok, mul_one]

theorem fixed (w : Wash) (int : ∀ t ∈ w.set, IntK t)
    (phase : ∀ a b', Price (fare b) b' → w.ok (fun t => KC.phase (a+t*b')))
    (d : SeatPoint) (f : K → Ticket b.page)
    (aff : ∃ x y, ∀ t, f t = x + t • y) :
    ∃ c, w.ok c ∧ ∀ t ∈ w.set, s.Admits d (f t) →
      s.dye d (f t) * conj (s.dye (PixelSite.slide u d) (f t)) = c t := by
  obtain ⟨L, r⟩ := h.edit v hu d
  obtain ⟨x, y, aff⟩ := aff
  obtain ⟨c, p, g⟩ := waiver int (phase (L x) (L y))
  refine ⟨c, p, fun t ht ok => ?_⟩
  obtain ⟨a, e⟩ := r _ ok
  rw [e]
  rw [aff, map_add, map_smul] at a ⊢
  exact g t ht a

theorem safe_party (f : Fuse b.page) (hf : f.Ready s) (d) :
    (Hop.slide u).Safe s.Admits (f.scan s d) (f.party s).scans := by
  refine h.safe v hu (fuse_valid f hf d)
    ⟨PixelSite.slide u d, rfl⟩ rfl rfl (fun _ => rfl)
    (fun _ _ => ⟨1, (one_mul _).symm, (one_mul _).symm⟩) ?_
  exact fun l => h.fixed v hu (.car f.rail) (fun _ ht => hf.int ht)
    (fun a _ p => rail_phase f.rail a p (by karith [hf.wage, h.fees])) d _
    ⟨_, _, fuse_affine f l⟩

theorem slip [Locate] : s.Slips u where
  lit x := (h.also_slide hu v.sound (0, 0, x)).lit
  back _ := (h.also_slide hu v.sound _).admits.mpr
  safe {P} g := by
    have val := (h.canvas v).scans g
    rcases g with (⟨d, ⟨_, rfl, p⟩, rfl⟩|⟨cen, q, d, o, rfl⟩)
    · exact h.safe v hu val (scan (h.shift_pose hu v.sound p))
        rfl rfl (fun _ => rfl) (fun _ _ => ⟨1, (one_mul _).symm, (one_mul _).symm⟩)
        (h.day_edit v hu p)
    · have o' : s.Open (d.2.2 + u) := (h.open_shift hu _).mp o
      refine h.safe v hu val (.inr ⟨cen, q, PixelSite.slide u d, o', rfl⟩)
        rfl rfl (fun _ => rfl) (fun _ _ => ⟨_, rfl, rfl⟩) ?_
      exact fun l => h.fixed v hu (.rate (j.toll q.hue q.tag)) (fun _ ht => ht.1)
        (fun a _ p => slow_phase a p ((h.rate _ _).trans (by karith [h.fees]))) d _
        ⟨_, _, fun t => q.slide_affine t l⟩
  ratio := by
    intro _ _ _ _ l L ok n
    obtain ⟨_, _, _, a⟩ := ok.entry n
    exact h.glaze hu h.locator v.sound a (fun i => L (.inl i))

end slip

theorem party (f : Fuse b.page) (hf : f.Ready s) : (f.party s).Valid s where
  valid :=
    { scans := by rintro _ ⟨d, rfl⟩; exact fuse_valid f hf d
      zero := (h.canvas v).zero
      add := (h.canvas v).add
      dye_zero := by
        rintro _ ⟨d, rfl⟩ t _
        change s.dye d ((fuse_equiv f t).toLinearMap 0) = _
        rw [LinearMap.map_zero, dye_zero]
      dye := by
        rintro _ ⟨d, rfl⟩ t _ _ _ _ _ a b
        change s.dye d ((fuse_equiv f t).toLinearMap (_ + _)) = _
        rw [map_add]
        exact h.dye_add v a b }
  wash := by rintro _ ⟨_, rfl⟩; rfl
  path := by rintro _ ⟨_, rfl⟩ _; rfl
  tiny := by
    refine ⟨tiny j, ?_⟩
    rintro _ hu _ ⟨d, rfl⟩
    exact h.safe_party v hu f hf d
  cover d := ⟨_, ⟨d, rfl⟩, rfl⟩

theorem closeup [Locate] : Closeup j s where
  toll _ := h.toll h.locator v.sound
  slip := ⟨_, fun _ hu => h.slip v hu⟩
  vivid _ _ := h.vivid v

omit v

theorem prelude [Locate] : Prelude j where
  lens := h.lens
  usher := h.usher
  frost := h.frost
  awake _ := h.awake
  glitter _ := h.glitter
  veil _ := h.veil
  closeup _ hs := h.closeup hs
  party _ := h.party

end Clockwork

end Aurora.Prelude
end

/-! ### Prelude in a guided calendar -/

open ZoomCalc Place Elastic Elastic.Symbol Aurora G.Head

theorem Guide.prelude [Request] [Design] [Forecast] [Zoom]
    [Touch.Battery] [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot]
    [Size] [Socket] [Geo.Camera] [Pen.Press] [G.Heads] [G.Lyre.Theory]
    [G.Quay] [G.Calendar] [EntryTheory] [ShowtimeTheory] [Place.Wire]
    [ArcTheory] [ElemTheory] [G.Wx.SkyTheory] [Geo.Locate]
    {i z r j} (h : Guide i z r j) (l : j.Locator) : Prelude j := by
  have k : Prelude.Supplied i z r j :=
    ⟨h, ⟨h.dawn, h.geometry, h.width⟩, fun {s} v =>
      ⟨_, h.wharf s v.sound (Prelude.valid_width i.y.year.f_pos v) .warm Season.warm_valid, rfl, rfl⟩⟩
  exact (k.clockwork l).prelude

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
