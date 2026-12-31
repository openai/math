module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Admission

/-!
# From a launched profile to a speaking slot

Two basic checks for rendering the raw seeds:

* Pulse confinement implies admission of the slot and incidence at
  every lit rendering that has nonzero launch value.
* Pocket-coordinate evaluation doesn't depend on axial deck choice;
  thus it is possible to transfer to a given Penrose window and back.

Remainder: low helpers for the Debut computation and
a step (`solo_eq`) towards liftability of the piecewise rendering.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Seed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place T.Glide
open scoped Classical ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b}

lemma mark_slide {a : Atlas b} (h : a.Meter) {c} (r) (ξ) {p}
    (hp : p ∈ a.window c) (t z v v' : K) :
    mark a c r ξ (slide t z p) (v + v') = mark a c r ξ p v + ![0,0,t,v'] := by
  unfold mark tuple row
  rw [h.time, h.unroll _ _ hp]
  change ![_, a.vert (a.tram _ _ _) - _, _, _] = _
  rw [h.vert]
  funext i
  fin_cases i <;> simp [Atlas.tram, Atlas.intercept, slide, vert, Atlas.vert]

section Spark
variable [FrameTheory] {v : Sprite b j.g} {o : Assay} {tests : List Touch.Test}
variable (h : j.a.Record v o tests) (g : j.Geometry)

include h g in
lemma intercept_unroll {c} (r job ξ) {p} (hp : p ∈ j.a.window c) :
    j.a.intercept c r (j.a.unroll c job ξ p) = j.a.intercept c r ((j.a.lensAt c).back p) := by
  obtain ⟨t,z,e⟩ := g.atlas.translate c (j.a.time c job ξ p) 0
  have l := h.meter.read job ξ hp
  have x : slide t z (j.a.unroll c job ξ p) ∈ Glass.patch := by
    simp [Glass.patch, slide]
    exact l.patch
  have y := (h.lit c).left x
  rw [e] at y
  change (j.a.lensAt c).back (j.a.send _ _ _) = _ at y
  rw [l.send] at y
  rw [y]
  simp [Atlas.intercept, slide]

include h in
lemma price_slope (r) {c} (w : j.a.works c r.node.job) : Price b.narrow (slope j.a c r) := by
  have l := (h.turf w).line (r := r) rfl
  have vz := l.z.mono (show 0 ≤ b.narrow by eprice [h.tariff.f])
  have cost : Price 0 (j.a.line c r).cost := by
    have d : Low 0 (2 : K) := by zprice []
    simpa [Line.cost] using ((vz.pow 2).add (l.x.pow 2)).div d
  exact l.z.sub (((h.clear.price.1.pow 3).mul cost).mono (by eprice [h.tariff.f]))

include h g in
theorem spark {s : Show j} (hs : s.Sound) (w) (k : Stem j.a) (f) :
    Spark.Fit s.program j.g w k.c k.r k.x →
    Spark.Shape b s.program.pad s.program.pulse w (Spark.toll s.program k.r k.x) f →
    ∀ ⦃p ξ v⦄, b.Shutter p → p ∈ j.a.window k.c →
      f (mark j.a k.c k.r ξ p v) ≠ 0 →
      s.program.Slot k.c k.job ξ p ∧ s.program.Hit k.c k.job p k.r := by
  intro fit shape p ξ v' hsht hp ne
  obtain ⟨hx,hy⟩ := shape.support _ ne
  refine ⟨⟨fit.works, fit.booked, hsht, hp, ?_⟩, rfl, fit.allows, ?_⟩
  · have l := h.meter.read k.job ξ hp
    have pulse := hs.program.pulse.2
    rw [l.pulse (by eprice [h.tariff.f, pulse])]
    have t := (price_slope h _ fit.works).mul l.patch.2
    rw [add_comm b.clock]
    let q := j.a.unroll k.c k.job ξ p
    change Price _ (j.a.vert q - slope j.a k.c k.r * q 3) at hy
    simpa only [q, sub_add_cancel] using hy.add (t.mono (by eprice [h.tariff.f, pulse]))
  · unfold Program.OnRay
    rw [← intercept_unroll h g k.r k.job ξ hp]
    exact hx

end Spark

/-! ## Audition and raw voices

We single out an audible stem among all shows. At nonzero voices we
will recover that it speaks in the current show. In this way **one**
linear rollout serves for all shows. -/

/-- Eligible in some show carrying its own grammar. -/
def Eligible (j : Jar b) (d : SeatPoint) (k : Stem j.a) : Prop :=
  ∃ s : Show j, s.Sound ∧ s.Grammar ∧ s.Speaks d k

lemma Eligible.unique (g : j.Geometry) {d} {k k' : Stem j.a}
    (e : Eligible j d k) (e' : Eligible j d k') (hw : k.word = k'.word) : k = k' := by
  obtain ⟨s, hs, gr, sp⟩ := e
  obtain ⟨t, ht, gr', sp'⟩ := e'
  have eq : k.code = k'.code := congrArg Prod.fst hw
  have r := gr.read sp
  have r' := gr'.read sp'
  have ray : k.r = k'.r := by rw [← r.point, eq, r'.point]
  have x : k.x = k'.x := by rw [← r.phrase, eq, r'.phrase]
  exact Prod.ext (g.seating.unique hs ht sp.active sp'.active).1 (Prod.ext ray x)

def audition (j : Jar b) (d : SeatPoint) (l : Ticket b.page) : Option (Stem j.a) :=
  if h : ∃ k, Eligible j d k ∧ k.word = l then some h.choose else none

lemma audition_spec {d l k} (hx : audition j d l = some k) :
    Eligible j d k ∧ k.word = l := by
  unfold audition at hx
  split at hx
  · next he => cases hx; exact he.choose_spec
  · cases hx

lemma audition_eq (g : j.Geometry) {d k} (e : Eligible j d k) :
    audition j d k.word = some k := by
  unfold audition
  split
  · next he => rw [he.choose_spec.1.unique g e he.choose_spec.2]
  · next he => exact (he ⟨k,e,rfl⟩).elim

/-- Lane rendering before taper or matrix polarization. -/
def card (j : Jar b) (F : Kick j.a) (k : Stem j.a) (ξ : K)
    (p : KV 4) (v : K) : SW.Lane KC :=
  KC.phase (j.a.note k.c k.r k.x ξ p) • F k (mark j.a k.c k.r ξ p v)

def exercise (j : Jar b) (F : Kick j.a) (d : SeatPoint) (k : Stem j.a) : SW.Lane KC :=
  card j F k (j.beat d) (j.here k.c d) (d.1 2)

def voice (j : Jar b) (f : K → K) (F : Kick j.a) (d : SeatPoint)
    (l : Ticket b.page) : SW.Lane KC :=
  match audition j d l with
  | none => 0
  | some k => (f (b.ann.level d.2.2) : KC) • exercise j F d k

def raw (v : Vignette j) (f : K → K) (F : Kick j.a)
    (d : SeatPoint) (l : Ticket b.page) : KM :=
  (v.view d.2.2 l.1).emit (voice j f F d l)

lemma raw_zero {v : Vignette j} {f F d l} (h : voice j f F d l = 0) :
    raw v f F d l = 0 := by
  rw [raw, h, (v.view ..).linear_emit.map_zero]

lemma raw_linear (v : Vignette j) (f) : IsLinearMap KC (raw v f) := by
  constructor
  · intro F G
    funext d l
    simp only [Pi.add_apply, raw]
    rw [← (v.view ..).linear_emit.map_add]
    cases h : audition j d l <;> simp [voice, h, exercise, card, smul_add]
  · intro c F
    funext d l
    simp only [Pi.smul_apply, raw]
    rw [← (v.view ..).linear_emit.map_smul]
    cases h : audition j d l <;>
      simp [voice, h, exercise, card, smul_comm _ c]

lemma card_ne {F : Kick j.a} {k ξ p v} (ne : card j F k ξ p v ≠ 0) :
    F k (mark j.a k.c k.r ξ p v) ≠ 0 :=
  fun e => ne (by rw [card, e, smul_zero])

lemma card_key {F : Kick j.a} {k ξ p v} (ne : card j F k ξ p v ≠ 0) : F k ≠ 0 :=
  fun e => card_ne ne (congrFun e _)

/-! ## Speaking criterion -/

variable [FrameTheory]

/-- Ambient launch assumptions for one show. -/
structure Ready (s : Show j) (F : Kick j.a) : Prop where
  sound : s.Sound
  showtime : j.Geometry
  admission : s.Admission
  record : ∃ v : Sprite b j.g, ∃ o tests, j.a.Record v o tests
  call : s.Call F

variable {s : Show j} {F : Kick j.a}

lemma Ready.audition_eq (h : Ready s F) {d k} (sp : s.Speaks d k) :
    audition j d k.word = some k :=
  Seed.audition_eq h.showtime ⟨s,h.sound,h.admission.grammar,sp⟩

lemma Ready.voice_eq (h : Ready s F) {d k} (sp : s.Speaks d k) (f) :
    Seed.voice j f F d k.word =
      (f (b.ann.level d.2.2) : KC) • exercise j F d k := by
  rw [Seed.voice, h.audition_eq sp]

namespace Ready
variable (h : Ready s F)

include h

lemma speaks {d : SeatPoint} {k : Stem j.a} (hlt : b.Lit d.2.2)
    (hw : j.here k.c d ∈ j.a.window k.c)
    (ne : F k (mark j.a k.c k.r (j.beat d) (j.here k.c d) (d.1 2)) ≠ 0) :
    s.Speaks d k := by
  obtain ⟨v,o,t,r⟩ := h.record
  have hn : F k ≠ 0 := fun e => ne (congrFun e _)
  have fit := h.call.setUp.fit (c := k.c) (r := k.r) (x := k.x) hn
  obtain ⟨q,pt,-⟩ := h.showtime.seating.center hlt hw
  obtain ⟨slot, hit⟩ := spark r h.showtime h.sound s.widths k (F k) fit
    (h.call.setUp.shape k.c k.r k.x) (h.showtime.seating.seated pt).shutter hw ne
  exact ⟨⟨hlt,slot⟩, fit.visible, fit.ne, fit.budget, hit⟩

lemma support {d l f} (ne : voice j f F d l ≠ 0) :
    ∃ k, s.Speaks d k ∧ k.word = l ∧ F k ≠ 0 := by
  cases hx : audition j d l with
  | none => exact (ne (by rw [voice, hx])).elim
  | some k =>
    obtain ⟨⟨t, -, -, sp⟩, hw⟩ := audition_spec hx
    have cn : card j F k (j.beat d) (j.here k.c d) (d.1 2) ≠ 0 :=
      fun e => ne (by simp [voice, hx, exercise, e])
    exact ⟨k, h.speaks sp.active.lit sp.active.slot.window (card_ne cn), hw, card_key cn⟩

lemma port {c q} (hp : q ∈ Glass.patch) :
    (j.a.lensAt c).port q ∈ j.a.window c := by
  obtain ⟨v,o,t,r⟩ := h.record
  simpa only [r.y_eq] using (r.lit c).into hp

lemma admits {d k} (sp : s.Speaks d k) (ne : F k ≠ 0) : s.Admits d k.word := by
  obtain ⟨q,pt,-⟩ := h.showtime.seating.center sp.active.lit sp.active.slot.window
  have fare := h.call.fare ne
  refine h.admission.affordable.pay sp.entry fare.budget ?_ fare.cellar
  rw [← pt.screen]
  exact fare.light pt.stalls.2 (h.port pt.stalls.1)

omit h [FrameTheory] in
lemma note {k : Stem j.a} (vis : k.r.Visible k.x) (ξ p) :
    j.a.note k.c k.r k.x ξ p = j.a.theme k.c k.page ξ p := by
  rw [Atlas.theme, Finset.sum_eq_single k.r]
  · simp [Stem.page, Ray.put_apply, vis.eq]
  · intro r _ ne
    simp [Stem.page, Ray.put_apply, ne, Atlas.note]
  · simp

lemma booth {k : Stem j.a} {d q} (pt : j.Point k.c d q) :
    card j F k (j.beat d) (j.booth k.c d q) (d.1 2) = exercise j F d k := by
  unfold exercise card
  have seat := h.showtime.seating.seated pt
  have hm :
      mark j.a k.c k.r (j.beat d) (j.booth k.c d q) (d.1 2)
        = mark j.a k.c k.r (j.beat d) (j.here k.c d) (d.1 2) := by
    obtain ⟨v,o,t,r⟩ := h.record
    obtain ⟨z,-,e⟩ := seat.deck
    rw [e]
    convert mark_slide r.meter k.r (j.beat d) seat.window 0 z (d.1 2) 0 using 1
    · rw [add_zero]
    · rw [show (![0,0,0,0] : KV 4) = 0 by funext i; fin_cases i <;> rfl, add_zero]
  rw [hm]
  by_cases e : F k (mark j.a k.c k.r (j.beat d) (j.here k.c d) (d.1 2)) = 0
  · rw [e, smul_zero, smul_zero]
  have sp := h.speaks seat.lit seat.window e
  rw [note sp.visible, note sp.visible, (h.admission.payable.curtain sp.entry).theme
    seat.view seat.screen]

end Ready

/-! ## Exposing a cell

On a single cell's screen a voice from that cell will have one simple
unconditional formula, even though we did not decide who speaks.
Also important is that a nonzero voice over any point has a
preimage on this screen, in its row seats. -/

def solo (j : Jar b) (f : K → K) (F : Kick j.a) (d : SeatPoint)
    (l : Ticket b.page) (c : j.a.Cell) : SW.Lane KC :=
  if (audition j d l).map Stem.c = some c then voice j f F d l else 0

/-- Pulse beat read on a cell's screen. -/
def dialHere (j : Jar b) (d : SeatPoint) (c : j.a.Cell) (q : KV 4) :=
  dial (d.2.1 + j.a.lamp.χ (j.booth c d q))

namespace Ready
variable (h : Ready s F) {f : K → K}
include h

lemma booth_speaks {k : Stem j.a} {d q} (pt : j.Point k.c d q)
    (ne : card j F k (j.beat d) (j.booth k.c d q) (d.1 2) ≠ 0) :
    s.Speaks d k := by
  rw [h.booth pt] at ne
  have seat := h.showtime.seating.seated pt
  exact h.speaks seat.lit seat.window (card_ne ne)

lemma pulse_pos : 0 < s.program.pulse := by
  obtain ⟨v,o,t,r⟩ := h.record
  exact lt_of_lt_of_le (by eprice [r.tariff.f]) h.sound.program.pulse.1

lemma pad_pos : 0 < s.program.pad := by
  obtain ⟨v,o,t,r⟩ := h.record
  exact lt_of_lt_of_le (by eprice [r.tariff.f]) h.sound.program.pad.1

lemma rowSeats {d k q} (sp : s.Speaks d k) (pt : j.Point k.c d q) :
    q ∈ j.a.rowSeats k.c k.r := by
  have seat := h.showtime.seating.seated pt
  refine (h.showtime.layout.born k.r sp.active.slot.works pt.stalls ?_).1
  rw [← seat.intercept]
  exact Price.high sp.hit.onRay h.pad_pos

lemma solo_support {d l c} (hne : solo j f F d l c ≠ 0) :
    ∃ k, s.Speaks d k ∧ k.word = l ∧ k.c = c ∧ F k ≠ 0 := by
  unfold solo at hne
  split at hne
  · next hc =>
    obtain ⟨k,sp,rfl,ne⟩ := h.support hne
    rw [h.audition_eq sp] at hc
    exact ⟨k,sp,rfl,Option.some.inj hc,ne⟩
  · exact (hne rfl).elim

lemma solo_preimage {d l c} (hne : solo j f F d l c ≠ 0) :
    ∃ q ∈ j.a.Seats c, j.a.screen c q = d.2.2 := by
  obtain ⟨k,sp,rfl,rfl,-⟩ := h.solo_support hne
  obtain ⟨q,pt,-⟩ := h.showtime.seating.center sp.active.lit sp.active.slot.window
  exact ⟨q,(h.rowSeats sp pt).1,pt.screen⟩

lemma dial_eq (dial_congr : ∀ a b, IntK (a-b) → dial a = dial b)
    {d c q} (pt : j.Point c d q) :
    j.beat d = dialHere j d c q := by
  apply dial_congr
  rw [add_sub_add_left_eq_sub]
  unfold Jar.booth
  simpa only [show b.ann.pocketChart ((j.a.lensAt c).port q) = d.2.2 from pt.screen]
    using h.showtime.seating.yaw d.1 pt.stalls.2

lemma level {c q} (hq : q ∈ Glass.patch) :
    b.ann.level (j.a.screen c q) = (j.a.lensAt c).port q 2 :=
  h.showtime.aperture.level (h.showtime.atlas.here (h.port hq))

lemma point_of_taper (lid : b.Taper f)
    {d : SeatPoint} {c q} (hq : q ∈ Glass.patch) (e : j.a.screen c q = d.2.2)
    (hf : f ((j.a.lensAt c).port q 2) ≠ 0) :
    j.Point c d q := by
  have a := h.showtime.aperture
  have hw := h.port (c := c) hq
  have hor := h.showtime.atlas.here hw
  refine ⟨⟨hq, (a.lit hor).mp ?_⟩, e⟩
  rw [a.lit_iff, a.level hor]
  refine ⟨⟨b.ann.pocket _,a.wide hor,rfl,?_⟩,hw.1,lid.floor hf⟩
  obtain ⟨v,o,t,r⟩ := h.record
  simpa [Ann.pocket, mul_div_cancel₀ _ r.tariff.a_low.ne_zero] using h.showtime.atlas.ap hw

theorem solo_eq (lid : b.Taper f) (dial_congr : ∀ a b, IntK (a-b) → dial a = dial b)
    {d : SeatPoint} (l : Ticket b.page) (k : Stem j.a)
    (er : k.r = l.1.point) (ex : k.x = l.1.phrase)
    {q} (hq : q ∈ Glass.patch) (e : j.a.screen k.c q = d.2.2) :
    solo j f F d l k.c =
      if k.word = l then
        (f ((j.a.lensAt k.c).port q 2) : KC) •
          card j F k (dialHere j d k.c q) (j.booth k.c d q) (d.1 2)
      else 0 := by
  have hl : b.ann.level d.2.2 = (j.a.lensAt k.c).port q 2 := e ▸ h.level hq
  by_cases hf : f ((j.a.lensAt k.c).port q 2) = 0
  · have vz : voice j f F d l = 0 := by
      cases x : audition j d l <;> simp [voice, x, hl, hf]
    rw [solo, vz, ite_self, hf]
    simp
  have pt := h.point_of_taper lid hq e hf
  rw [← h.dial_eq dial_congr pt]
  by_cases sp : s.Speaks d k ∧ k.word = l
  · obtain ⟨sp,rfl⟩ := sp
    rw [ite_eq_left rfl, solo, h.audition_eq sp, Option.map_some, ite_eq_left rfl,
      h.voice_eq sp, hl, h.booth pt]
  have vz : solo j f F d l k.c = 0 := by
    by_contra ne
    obtain ⟨k',sp',rfl,hc,-⟩ := h.solo_support ne
    have r := h.admission.grammar.read sp'
    have eq : k = k' := Prod.ext hc.symm (Prod.ext (er.trans r.point) (ex.trans r.phrase))
    exact sp (by rw [eq]; exact ⟨sp',rfl⟩)
  rw [vz]
  split
  · next ew =>
    have cz := not_ne_iff.mp fun ne => sp ⟨h.booth_speaks pt ne, ew⟩
    rw [cz, smul_zero]
  · rfl

end Ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Seed
