module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Hall.EntryHall
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.BandSlowPurse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Painting a ticket

The combined fee on a slot entry, for ADS `dann` (F.D):
multiply the leg phase by the demodulation (`dye`) for the paired ticket.
We calculate it purely in slot data plus a constant royalty from the stream bank
and the small tip. This gives the axial formula for dye. Under weather probes
only two terms, **cash and echo**, matter for whether paint is Arc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Hall

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place G.Head T.Glide
open scoped FastAdd ComplexConjugate Classical

variable [Request] [Design] [Forecast] [Zoom] {b : Book} {j : Jar b}

section

variable {s : Show j} {d : SeatPoint} {c : j.a.Cell} {job : Job b.page}
  {e : Code b.page K} {y : Slate b.page K} {l l' : Ticket b.page}
  {k : Stem j.a} {q : KV 4}

/-- Combined fee on an entry. -/
def paint (s : Show j) (c : j.a.Cell) (d : SeatPoint)
    (e : Code b.page K) (y : Slate b.page K) : KC :=
  s.dye d (e, Slate.copy y) * KC.phase (j.a.theme c y (j.beat d) (j.here c d))

abbrev tender (b : Book) (y : Slate b.page K) : K :=
  Slate.cash y * b.cashUnit

section

variable {a : Atlas b} (C : a.Cell)

lemma intercept_slide (r t z q) :
    a.intercept C r (slide t z q) = a.intercept C r q := by
  simp [Atlas.intercept, slide]

lemma echo_slide (P : Program a) (job y t z q) :
    P.echo C job y (slide t z q) = P.echo C job y q := by
  simp only [Program.echo, intercept_slide]

end

omit [Request] [Design] [Forecast] in
lemma phase_turn {i z} (h : IntK i) (t : Turn z) :
    KC.phase (i*z) = 1 := by
  exact Eq.trans (congrArg KC.phase (by field_simp [K.pi_pos.ne'])) (h.mul t).wave_eq_one

namespace Adapted

variable (A : Adapted s)
include A

lemma ticket (u : s.Entry d c job e y) : j.a.Ticket c job y :=
  (A.receipt u.slot.works).ticket (owned u)

lemma deck_phase (u : s.Active d c job) (ticket : j.a.Ticket c job y)
    (int : ∀ r i, IntK (y r i))
    {p} (hp : p ∈ j.a.window c) (eq : b.ann.pocketChart p = flight d.1 d.2.2) :
    KC.phase (j.a.theme c y (j.beat d) (j.here c d)) =
      KC.phase (j.a.theme c y (j.beat d) p) := by
  obtain ⟨z, _, t, rfl⟩ := A.geo.atlas.deck u.slot.window hp ((A.here u).trans eq.symm)
  have turn : KC.phase (z * Atlas.unit b * j.a.toll c y) = 1 := by
    refine Eq.trans (congrArg _ ?_) (phase_turn (ticket.toll int) t)
    unfold Atlas.unit Book.cashUnit
    field_simp [A.tar.mz.ne_zero]
  rw [ticket.slide _ u.slot.window, zero_mul, add_zero, KC.phase_add, turn, mul_one]

lemma deck (u : s.Entry d c job e y)
    {p} (hp : p ∈ j.a.window c) (eq : b.ann.pocketChart p = flight d.1 d.2.2) :
    KC.phase (j.a.theme c y (j.beat d) (j.here c d)) =
      KC.phase (j.a.theme c y (j.beat d) p) :=
  A.deck_phase u.toActive (A.ticket u) (ints u) hp eq

omit A in
lemma shift_geometry (sturdy : s.Sturdy) (d ζ) :
    j.beat (PixelSite.shift d ζ) = j.beat d ∧
    ∀ c, j.here c (PixelSite.shift d ζ) =
      slide 0 (ζ * 3 / b.ann.pocketUnit) (j.here c d) := by
  refine ⟨congrArg (fun z => dial (d.2.1+z)) (sturdy.shift d ζ).1, fun c => ?_⟩
  unfold Jar.here PixelSite.shift Book.fly slide
  rw [add_assoc]
  congr 1
  funext i
  fin_cases i <;> simp
  ring

variable [Wire]

lemma ink (u : s.Entry d c job e y) :
    s.dye d (e, Slate.copy y) =
      KC.phase (j.a.tip A.sprite c job y (j.beat d) (j.here c d) +
        tender b y * j.here c d 1 -
        j.a.theme c y (j.beat d) (j.here c d) -
        2*K.pi*(s.program.echo c job e.1 (j.a.unroll c job (j.beat d) (j.here c d)) +
          royalty j (Slate.copy y) job)) := by
  change KC.phase (-(s.wage d e)) * j.dyeG d (Slate.copy y) = _
  rw [A.wage u.toActive, A.loan_stream u u.slot.window (A.here u.toActive), ← KC.phase_add]
  congr 1
  rw [Program.wage, Atlas.tip, rect_eq u, tender, Book.cashUnit, Atlas.unit]
  ring

lemma unit (u : s.Entry d c job e y) :
    conj (s.dye d (e, Slate.copy y)) * s.dye d (e, Slate.copy y) = 1 := by
  rw [A.ink u, KC.conj_phase, ← KC.phase_add, neg_add_cancel, KC.phase_zero]

lemma shift_dye (sturdy : s.Sturdy) (u : s.Entry d c job e y) (ζ) :
    s.dye (PixelSite.shift d ζ) (e, Slate.copy y) =
      s.dye d (e, Slate.copy y) * KC.phase ((Slate.cash y * b.mz - j.a.toll c y) * ζ) := by
  rw [A.ink ((sturdy.shift d ζ).2.entry.mp u), A.ink u, ← KC.phase_add]
  congr 1
  obtain ⟨beat, here⟩ := shift_geometry sturdy d ζ
  rw [beat, here, (A.change u.slot.works (owned u)).slide _ u.slot.window,
      (A.ticket u).slide _ u.slot.window, A.meter.unroll _ _ u.slot.window,
      Atlas.tram, echo_slide]
  let z := ζ * 3 / b.ann.pocketUnit
  rw [show slide 0 z (j.here c d) 1 = j.here c d 1 + z from rfl,
      show z * Atlas.unit b = ζ by unfold z Atlas.unit; field_simp [A.tar.unit_low.ne_zero],
      mul_add, show tender b y * z = Slate.cash y * b.mz * ζ by
        unfold tender z Book.cashUnit; field_simp [A.tar.unit_low.ne_zero]]
  ring

lemma rgba (u : s.Entry d c job e y) :
    paint s c d e y =
      KC.phase (j.a.tip A.sprite c job y (j.beat d) (j.here c d)) *
        KC.phase (tender b y * j.here c d 1) *
        KC.wave (-royalty j (Slate.copy y) job) *
        KC.wave (-s.program.echo c job e.1 (j.a.unroll c job (j.beat d) (j.here c d))) := by
  rw [paint, A.ink u]
  simp only [KC.wave, ← KC.phase_add]
  congr 1
  ring

omit [Wire] in
lemma echo_box (u : Box j c d q) (job) (z) :
    s.program.echo c job z (j.a.unroll c job (j.beat d) (j.here c d)) =
      s.program.echo c job z q := by
  trans s.program.echo c job z (j.pen c job d q)
  · obtain ⟨_, _, eq⟩ := u.deck
    rw [Jar.pen, eq, A.meter.unroll _ _ u.window, Atlas.tram, echo_slide]
  obtain ⟨_, _, eq⟩ := u.pen_slide job
  rw [eq, echo_slide]

lemma colors (u : s.Entry d c job e y) (B : Box j c d q) :
    paint s c d e y =
      KC.phase (j.a.tip A.sprite c job y (j.beat d) (j.booth c d q)) *
        KC.phase (tender b y * j.booth c d q 1) *
        KC.wave (-royalty j (Slate.copy y) job) *
        KC.wave (-s.program.echo c job e.1 q) := by
  obtain ⟨z, t, eq⟩ := B.deck
  have turn : KC.phase (tender b y * z) = 1 := by
    rw [tender, mul_assoc]
    exact phase_turn (Wire.law.int_cash (int u)) t
  rw [A.rgba u, A.echo_box B, eq, (A.change u.slot.works (owned u)).slide _ B.window,
      show slide 0 z (j.here c d) 1 = j.here c d 1 + z from rfl,
      mul_add, KC.phase_add, turn, mul_one]

lemma tender_price (u : s.Entry d c job e y) : Price (-b.i 4) (tender b y) := by
  have cash : Price (-b.i 3) (Slate.cash y) :=
    Price.sum fun a _ =>
      let bd : Budget j.a j.g s.program.level job (tap y a) :=
        Wire.law.funded_tap (funded u) a
      (bd _).price.mono (neg_le_neg A.cost_lt.le)
  exact (cash.mul A.tar.cash_price).mono (by eprice [A.pos])

end Adapted

lemma beat_price (j : Jar b) (d) : Price 0 (j.beat d) :=
  Price.one.of_le (sub_nonneg.mpr (K.floor_le _))
    (sub_le_iff_le_add'.mpr (K.lt_floor_add_one _).le)

namespace Adapted
open scoped XPay

variable (A : Adapted s)
include A

lemma tip_price (u : s.Entry d c job e y)
    (d') {p} (hp : p ∈ j.a.window c) :
    Price (0.1*b.d) (j.a.tip A.sprite c job y (j.beat d') p) :=
  (A.change u.slot.works (owned u)).price
    ((A.entry_price u).mono (neg_le_neg A.i43.le)) (beat_price j d') p hp

/-! ## Weather charges -/

variable [ElemTheory] {w : Widths} {d : K → SeatPoint} {q : K → KV 4}

lemma tip_arc (u : s.Entry (d 0) c job e y) (g : Gallery j w s.x c d q) :
    Arc fun t => KC.phase (j.a.tip A.sprite c job y (j.beat (d t)) (j.booth c (d t) (q t))) := by
  apply (hol_phase 0).arc
  · exact (A.change u.slot.works (owned u)).hol.arc (c := fun t => (_, _))
      ⟨g.beat, g.cost.arc⟩ fun _ ht => ⟨Set.mem_univ _, (g.see ht).view⟩
  intro t ht
  change High 0 (_ - 0)
  rw [sub_zero]
  exact (A.tip_price u (d t) (g.see ht).view).high (by xpay b.yr.pos [])

omit A in
lemma cash_arc (g : Gallery j w s.x c d q)
    (cash : Price (-w.time) (tender b y)) (axial : w.axial → Slate.cash y = 0) :
    Arc fun t => KC.phase (tender b y * j.booth c (d t) (q t) 1) := by
  by_cases h : w.axial
  · rw [tender, axial h, zero_mul]
    simp only [zero_mul]
    exact .const _
  apply (hol_phase (tender b y * j.booth c (d 0) (q 0) 1)).arc
  · exact (Arc.const _).mul (g.cost.arc 1)
  intro t ht
  change High 0 (_ * _ - _)
  rw [← mul_sub]
  simpa only [neg_add_cancel, Pi.sub_apply] using cash.mul_high ((g.cost.week ht).2.1 h)

variable [Wire]

lemma cash_small {p : K → K} {d} (u : s.Entry d c job e y)
    (hp : Arc p) (small : ∀ t ∈ delta, Price (0.8*b.d) (p t - p 0)) :
    Arc fun t => KC.phase (tender b y * p t) := by
  apply (hol_phase (tender b y * p 0)).arc
  · exact (Arc.const _).mul hp
  intro t ht
  change High 0 (_ * _ - _)
  rw [← mul_sub]
  exact ((A.tender_price u).mul (small t ht)).high (by eprice [A.pos])

lemma paint_arc (u : s.Entry (d 0) c job e y) (g : Gallery j w s.x c d q)
    (cash : Arc fun t => KC.phase (tender b y * j.booth c (d t) (q t) 1))
    (echo : Arc fun t => KC.wave (-s.program.echo c job e.1 (q t))) :
    Arc fun t => paint s c (d t) e y :=
  ((((A.tip_arc u g).mul cash).mul (Arc.const _)).mul echo).congr
    fun _ ht => (A.colors (g.enter A.ok zero_mem_delta ht u) (g.see ht)).symm

lemma curtain (sturdy : s.Sturdy) {d} (u : s.Entry d c job e y) : s.Curtain c job d e y where
  theme := A.deck u
  unit := A.unit u
  shift := A.shift_dye sturdy u
  ratio {d' t} no cash pose ht eq := by
    subst d
    obtain ⟨_, g⟩ := A.pose_day pose ht u.toActive
    refine A.paint_arc (g.enter A.ok ht zero_mem_delta u) g (cash_arc g cash False.elim) ?_
    simp only [Program.echo, no, Bool.false_eq_true, ↓reduceIte]
    exact .const _

lemma admission (w : Warm j) (sturdy : s.Sturdy)
    (tiny : ∀ ⦃d : K → SeatPoint⦄ ⦃l⦄, Arc d → Set.MapsTo d delta (disc j.wide (d 0)) →
      b.Lit (d 0).2.2 → s.Admits (d 0) l → Arc (fun z => s.dye (d z) l)) :
    s.Admission :=
  ⟨A.grammar, A.affordable w, sturdy, A.aged,
    A.payable w sturdy (fun _ _ _ _ _ => A.curtain sturdy) tiny⟩

end Adapted

/-! ## Echo widths -/

section
variable {m : Menu} (job : Job m)

abbrev leg (f : Edge job.kind) (p : Part) := ((Node.root job).ask f).hit p
abbrev mate (f : Edge job.kind) := leg job f dims.mate
abbrev badgeRay (f : Edge job.kind) := leg job f dims.mark
abbrev credit (y : Slate m K) (f : Edge job.kind) :=
  y (mate job f) (job.date, .echo) - y (badgeRay job f) (job.date, .echo)
end

section
variable (P : Program j.a)

lemma echo (c job y q) :
    P.echo c job y q =
      if P.delay job then ∑ f, credit job y f * j.a.intercept c (mate job f) q else 0 :=
  rfl

lemma echo_diff {q q' p p'} (eq : P.delay job → q-q' = p-p') :
    P.echo c job y q - P.echo c job y q' = P.echo c job y p - P.echo c job y p' := by
  simp only [echo]
  split
  next h =>
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun f _ => congrArg _ ?_
    have e := eq h
    simp only [Atlas.intercept]
    have i := congrFun e 2
    have k := congrFun e 3
    simp only [Pi.sub_apply] at i k
    linear_combination i - (j.a.line c (mate job f)).vX * k
  · rfl

lemma echo_credit {y y' : Slate b.page K}
    (eq : P.delay job → ∀ f, credit job y f = credit job y' f) :
    P.echo c job y q = P.echo c job y' q := by
  simp only [echo]
  split
  next h => simp only [eq h]
  · rfl

lemma echo_arc {q : K → KV 4} (a : Arc q) :
    Arc fun t => P.echo c job y (q t) := by
  simp only [echo]
  split
  · exact Arc.sum fun f _ => (Arc.const _).mul
      (((a 2).sub ((Arc.const _).mul (a 3))).sub (.const _))
  · exact .const _

lemma echo_high (h : Hall j) (w : j.a.works c job)
    {p q : KV 4} {x : ℝ} (q₂ : High x (p 2 - q 2)) (q₃ : High x (p 3 - q 3))
    (pay : P.delay job → ∀ f, Price (-x) (credit job y f)) :
    High 0 (P.echo c job y p - P.echo c job y q) := by
  simp only [echo]
  split
  next d =>
    rw [← Finset.sum_sub_distrib]
    refine High.sum fun f _ => ?_
    have speed : Price 0 (j.a.line c (mate job f)).vX :=
      h.tar.stretch.price.of_abs_le ((h.gap w).slope rfl).lt.le
    rw [← mul_sub, Atlas.intercept, Atlas.intercept, sub_sub_sub_cancel_right,
        sub_sub_sub_comm, ← mul_sub]
    have v := speed.mul_high q₃
    rw [zero_add] at v
    exact ((pay d f).mul_high (q₂.sub v)).mono (neg_add_cancel x).ge
  · rw [sub_self]; exact .zero

lemma echo_wave [ElemTheory] (h : Hall j) (w : j.a.works c job)
    {q : K → KV 4} (a : Arc q) {x : ℝ}
    (spatial : ∀ ⦃t⦄, t ∈ delta →
      High x (q t 2 - q 0 2) ∧ High x (q t 3 - q 0 3))
    (pay : P.delay job → ∀ f, Price (-x) (credit job y f)) :
    Arc fun t => KC.wave (- P.echo c job y (q t)) :=
  (hol_wave (- P.echo c job y (q 0))).arc (echo_arc P a).neg fun _ ht => by
    obtain ⟨s, t⟩ := spatial ht
    change High 0 (-_ - _)
    rw [← neg_sub']
    exact (echo_high P h w s t pay).neg

end

omit [Request] [Design] [Forecast] in
lemma arc_conj {f : K → KC} (a : Arc f) : Arc (fun t => conj (f t)) := by
  constructor
  · simpa using a.re
  · simpa using a.im.neg

namespace Adapted
variable (A : Adapted s)
include A

/-! ## Ratio for rail transport -/

variable [Wire]

lemma ratio [ElemTheory] {w : Widths} {d d' : K → SeatPoint} {q q' : K → KV 4}
    (u : s.Entry (d 0) c job e y) (g : Gallery j w s.x c d q)
    (u' : s.Entry (d' 0) c job e y) (g' : Gallery j w s.x c d' q')
    (price : ∀ t ∈ delta, Price (0.8*b.d)
      (j.booth c (d t) (q t) - j.booth c (d' t) (q' t)))
    (shift : s.program.delay job → ∀ t ∈ delta, q t - q' t = q 0 - q' 0) :
    Arc fun t => paint s c (d t) e y * conj (paint s c (d' t) e y) := by
  have cash := A.cash_small u ((g.cost.arc 1).sub (g'.cost.arc 1))
    (fun _ ht => (price _ ht 1).sub (price _ zero_mem_delta 1))
  refine ((((A.tip_arc u g).mul (arc_conj (A.tip_arc u' g'))).mul cash).mul
    (Arc.const (KC.wave (- (s.program.echo c job e.1 (q 0) -
      s.program.echo c job e.1 (q' 0)))))).congr ?_
  intro t ht
  beta_reduce
  rw [A.colors (g.enter A.ok zero_mem_delta ht u) (g.see ht),
      A.colors (g'.enter A.ok zero_mem_delta ht u') (g'.see ht),
      ← echo_diff s.program (fun m => shift m _ ht)]
  simp only [KC.wave, KC.conj_phase, ← KC.phase_add]
  congr 1
  ring

end Adapted

/-! ## A curtain over neighboring patrons -/

omit [Request] [Design] [Forecast] in
lemma radial {w : ℝ} {q q' : KV 4} (h : q' ∈ disc w q) :
    ∃ r, Arc r ∧ Set.MapsTo r delta (disc w q) ∧ r 0 = q ∧ ∃ t ∈ delta, r t = q' := by
  obtain ⟨v, lt, p⟩ := mem_disc.mp h
  have dir := (Price.mon (-(v - w))).smul p
  rw [show -(v - w) + v = w by abel] at dir
  refine ⟨_, .line _ _, mapsTo_line_disc _ dir, by rw [zero_smul, add_zero], mon (v-w), ?_, ?_⟩
  · exact (Price.mon _).high (sub_pos.mpr lt)
  · rw [smul_smul, ← mon_add, add_neg_cancel, mon_zero, one_smul, add_sub_cancel]

lemma patron_eq (h : j.Point c d q) : j.patron c d q = d :=
  Prod.ext rfl (Prod.ext rfl h.screen)

namespace Adapted

variable (A : Adapted s)
include A

lemma price_i50 : max s.x (b.clock + s.x) ≤ b.i 50 :=
  (max_le_max A.ok.x.2 (add_le_add le_rfl A.ok.x.2)).trans
    (max_le (by eprice [A.pos]) (by eprice [A.pos]))

lemma pos_i50 : 0 ≤ b.i 50 :=
  le_trans (le_max_of_le_left A.x_pos.le) A.price_i50

variable {r : K → KV 4}

lemma route (u : s.Entry (j.patron c d (r 0)) c job e y)
    (p : j.Point c (j.patron c d (r 0)) (r 0))
    (a : Arc r) (m : Set.MapsTo r delta (disc (b.i 50) (r 0))) :
    Gallery j s.widths s.x c (fun t => j.patron c d (r t)) r :=
  A.gallery A.moderate (A.geo.weather.small A.moderate (A.beat u.toActive)
    r a zero_mem_delta p fun _ ht => (mem_disc.mp (m ht)).mono A.price_i50)

lemma patron_entry (u : s.Entry d c job e y)
    (p : j.Point c d q) {q'} (m : q' ∈ disc (b.i 50) q) :
    s.Entry (j.patron c d q') c job e y ∧ j.Point c (j.patron c d q') q' := by
  obtain ⟨r, a, m', rfl, t, ht, rfl⟩ := radial m
  have v : s.Entry (j.patron c d (r 0)) c job e y := by rwa [patron_eq p]
  have g := A.route v (by rwa [patron_eq p]) a m'
  exact ⟨g.enter A.ok zero_mem_delta ht v, g.point ht⟩

variable [Wire]

lemma patron_credit (u : s.Entry d c job e y) (f) :
    Price (-b.i 50) (credit job e.1 f) := by
  have pay (r) (i) : Price (-b.i 50) (e.1 r i) :=
    let bd : Budget j.a j.g s.program.level job (e.1 r) := funded_e u r
    (bd i).price.mono (neg_le_neg (A.cost_lt.le.trans (by eprice [A.pos])))
  exact (pay ..).sub (pay ..)

lemma cover [ElemTheory] (u : s.Entry d c job e y) (p : j.Point c d q) :
    Hol (fun r =>
      let d' := j.patron c d r
      s.dye d' (e, Slate.copy y) * KC.phase (j.a.theme c y (j.beat d') (j.booth c d' r)))
      (disc (b.i 50) q) := by
  intro r a m
  obtain ⟨v, k⟩ := A.patron_entry u p (m zero_mem_delta)
  rw [← disc_eq (m zero_mem_delta)] at m
  have g := A.route v k a m
  have echo := echo_wave s.program A.toHall u.slot.works a
    (fun _ ht => let l := mem_disc.mp (m ht); ⟨l.apply 2, l.apply 3⟩)
    (fun _ => A.patron_credit u)
  refine (A.paint_arc v g (A.cash_small v (g.cost.arc 1) ?_) echo).congr ?_
  · intro t ht
    have price := (A.geo.layout.neighbors k.stalls ((mem_disc.mp (m ht)).mono A.pos_i50)).2.2
    unfold Jar.booth Jar.patron Book.fly slide
    dsimp only [Pi.add_apply]
    rw [add_sub_add_right_eq_sub]
    exact price 1
  · intro t ht
    have B := g.see ht
    have entry := g.enter A.ok zero_mem_delta ht v
    beta_reduce
    rw [paint, A.deck entry B.view B.screen]

end Adapted
end

/-!
# Echo and delayed sparks, shear slowness

At a delayed slot the rectified echo reads the actual difference between
mate and marker digits on any entry. On a mate speaker, this is the speaker
frequency on the mate rail intercept. On other speakers it is harmless under
the timeliness condition.

On a shear probe the echo charges stay fixed, and the fee is slow after
refunding mask rotation.
-/

section

variable {s : Show j} {d : SeatPoint} {c : j.a.Cell} {job : Job b.page}
  {e : Code b.page K} {y : Slate b.page K} {l l' : Ticket b.page}
  {k : Stem j.a} {q : KV 4}

section
variable {m : Menu} (job : Job m)

omit [Zoom] in
lemma leg_part (f : Edge job.kind) (p) : (leg job f p).part = p :=
  Dim.part_hit ..

lemma cap_credit (f p) (x : Chit m K) :
    (leg job f p).cap x (job.date, .echo) = x (job.date, .echo) := by
  rw [Ray.cap_at, ite_eq_left ⟨le_refl job.date, trivial⟩]

variable [Wire]

lemma credit_rect (kind : job.kind = .cut ∨ job.kind = .star)
    {y : Slate m K} (stop : ∀ r, r.node.job = job → job.date < r.node.date → y r = 0) (f) :
    credit job (rect y) f = credit job y f := by
  unfold credit mate badgeRay leg
  rw [Wire.law.rect_root _ kind stop, Wire.law.rect_root _ kind stop,
      Pi.sub_apply, Pi.sub_apply, cap_credit, cap_credit, sub_sub_sub_cancel_right]

end

omit [Zoom] in
lemma sole_leg {m : Menu} (job : Job m)
    (kind : job.kind = .cut ∨ job.kind = .star) (r : Ray m)
    (eq : r.node = .root job) {p} (hr : r.part = p) :
    ∃! f, leg job f p = r := by
  subst p
  rcases r with ⟨n, z⟩
  change n = _ at eq
  subst n
  cases job with
  | star => exact ⟨(), rfl, fun _ _ => rfl⟩
  | loom => rcases kind with e|e <;> contradiction
  | cut t =>
    refine ⟨z.1, rfl, ?_⟩
    intro f hf
    change (Ray.mk (.root (.cut t)) (f, z.2)) = _ at hf
    cases z
    cases hf
    rfl

namespace Adapted

variable (A : Adapted s)
include A

lemma last (u : s.Entry d c job e y) (delay : s.program.delay job)
    (r) (ne : y r ≠ 0) :
    r.node = .root job := by
  have h := u.witness.hit ne
  obtain rfl := h.job
  exact A.ok.program.root_of_delay h.allows delay

lemma credit_paid [Wire] (u : s.Entry d c job e y) (delay : s.program.delay job) (f) :
    credit job e.1 f = credit job y f := by
  rw [← rect_eq u]
  refine credit_rect _ (A.ok.program.delay delay).1 ?_ f
  intro r _ lt
  by_contra ne
  rw [A.last u delay r ne] at lt
  exact lt.false

lemma echo_paid [Wire] (u : s.Entry d c job e y) (q) :
    s.program.echo c job e.1 q = s.program.echo c job y q :=
  echo_credit _ (A.credit_paid u)

omit A in
lemma credit_stem (u : s.Speaks d k) (f) :
    credit k.job k.page f =
      (if mate k.job f = k.r then k.x (k.job.date, .echo) else 0) -
      (if badgeRay k.job f = k.r then k.x (k.job.date, .echo) else 0) := by
  unfold credit Stem.page
  simp only [Ray.put_apply, u.visible.eq]
  split <;> split <;> rfl

lemma mate_echo (u : s.Speaks d k)
    (delay : s.program.delay k.job) (hr : k.r.part = dims.mate) (q) :
    s.program.echo k.c k.job k.page q =
      k.x (k.job.date, .echo) * j.a.intercept k.c k.r q := by
  obtain ⟨f₀, h, only⟩ := sole_leg _ (A.ok.program.delay delay).1 _
    (A.ok.program.root_of_delay u.hit.allows delay) hr
  change mate k.job f₀ = k.r at h
  have ne (f) : badgeRay k.job f ≠ k.r :=
    fun e => dims.mate_ne (hr.symm.trans ((congrArg Ray.part e.symm).trans (leg_part ..)))
  rw [echo, ite_eq_left delay, Finset.sum_eq_single_of_mem f₀ (Finset.mem_univ _)]
  · rw [credit_stem u, ite_eq_left h, ite_eq_right (ne _), sub_zero, h]
  intro f _ hf
  rw [credit_stem u, ite_eq_right (fun e => hf (only f e)), ite_eq_right (ne _), sub_self, zero_mul]

omit A in
lemma credit_price (u : s.Speaks d k) (hr : k.r.part ≠ dims.mate)
    {x} (timely : k.r.part = dims.mark → Price x (k.x (k.job.date, .echo))) (f) :
    Price x (credit k.job k.page f) := by
  have ne : mate k.job f ≠ k.r :=
    fun e => hr ((congrArg Ray.part e.symm).trans (leg_part ..))
  rw [credit_stem u, ite_eq_right ne]
  refine Price.zero.sub ?_
  split
  next e => exact timely ((congrArg Ray.part e.symm).trans (leg_part ..))
  · exact .zero

end Adapted

/-! ## The launch tuple -/

def point (j : Jar b) (k : Stem j.a) (d : SeatPoint) :=
  mark j.a k.c k.r (j.beat d) (j.here k.c d) (d.1 2)

lemma tuple_tram (h : Hall j) (c r z q t v) :
    tuple j.a c r (j.a.tram c z q) t v = tuple j.a c r q t v := by
  have vert : Engine.Aurora.vert j.a (j.a.tram c z q) = Engine.Aurora.vert j.a q :=
    h.meter.vert ..
  have sq : j.a.tram c z q 3 = q 3 := add_zero _
  rw [tuple, row, sq, vert, Atlas.tram, intercept_slide]
  rfl

lemma point_eq (h : Hall j) (k : Stem j.a) (B : Box j k.c d q) :
    point j k d = mark j.a k.c k.r (j.beat d) (j.booth k.c d q) (d.1 2) := by
  obtain ⟨_, _, hp⟩ := B.deck
  rw [hp, mark, h.meter.time, h.meter.unroll _ _ B.window, h.tuple_tram, add_zero]
  rfl

lemma point_zero (h : Hall j) (k : Stem j.a) (B : Box j k.c d q) :
    point j k d 0 = j.a.intercept k.c k.r q := by
  obtain ⟨_, _, eq⟩ := B.pen_slide k.job
  rw [h.point_eq k B]
  change j.a.intercept k.c k.r (j.pen k.c k.job d q) = _
  rw [eq, intercept_slide]

namespace Adapted

variable (A : Adapted s)
include A

variable {w : Widths} {d : K → SeatPoint} {q : K → KV 4} {F : Kick j.a}

lemma peeled (o : s.Offers w F) (wx : w.x ≤ s.x)
    (u : s.Speaks (d 0) k) (g : Gallery j w s.x k.c d q) :
    Arc fun t => Spark.slow (F k) (Spark.toll s.program k.r k.x) (point j k (d t)) := by
  obtain ⟨m, bx⟩ := g.cost.mark k.r u.active.slot.works wx
  exact ((o.setUp.shape k.c k.r k.x).hol _ |>.arc m bx).congr
    (fun _ ht => congrArg _ (A.point_eq k (g.see ht)).symm)

variable [ElemTheory]

lemma peeled_echo (o : s.Offers w F) (ne : F k ≠ 0) (wx : w.x ≤ s.x)
    (u : s.Speaks (d 0) k) (g : Gallery j w s.x k.c d q) :
    Arc fun t =>
      KC.wave (-s.program.echo k.c k.job k.page (q t)) • F k (point j k (d t)) := by
  have a := A.peeled o wx u g
  rw [Spark.toll] at a
  split at a
  next yes =>
    refine a.congr fun t ht => ?_
    beta_reduce
    rw [A.mate_echo u yes.1 yes.2, Spark.slow, A.point_zero k (g.see ht)]
  next no =>
    rw [Spark.slow_off] at a
    refine (echo_wave s.program A.toHall u.active.slot.works g.arc
      (fun _ ht => g.cost.spatial ht)
      (fun delay => credit_price u (fun k => no ⟨delay, k⟩)
        ((o.setUp.fit ne).timely delay))).smul' a

variable [Wire]

lemma spark (o : s.Offers w F) (wx : w.x ≤ s.x)
    (u : s.Speaks (d 0) k) (g : Gallery j w s.x k.c d q) :
    Arc fun t =>
      paint s k.c (d t) k.code k.page • F k (point j k (d t)) := by
  by_cases ne : F k = 0
  · simp only [ne, Pi.zero_apply, smul_zero]
    exact .const _
  have fare := o.fare ne
  refine ((((A.tip_arc u.entry g).mul (cash_arc g fare.bill fare.axial)).mul
    (Arc.const (KC.wave (-royalty j (Slate.copy k.page) k.job)))).smul'
      (A.peeled_echo o ne wx u g)).congr fun t ht => ?_
  beta_reduce
  rw [A.colors (g.enter A.ok zero_mem_delta ht u.entry) (g.see ht), smul_smul,
      A.echo_paid u.entry]

end Adapted

/-! ## Shears -/

/-- The paint on an individual speaker. -/
abbrev pigment (s : Show j) (d : SeatPoint) (k : Stem j.a) :=
  paint s k.c d k.code k.page

section
variable {a : Atlas b} (q : Shear b.page)

lemma aim {job} (ne : q.dir job ≠ 0) :
    ∃ t, job = .cut t ∧ q.hue = t.hue ∧ q.pool = t.pool := by
  cases job with
  | cut t =>
    rw [Shear.dir] at ne
    split at ne
    next h =>
      refine ⟨_, rfl, h, ?_⟩
      by_contra k
      exact ne (congrFun (Purse.embed_ne _ _ k) _)
    · exact (ne rfl).elim
  | _ => exact (ne rfl).elim

lemma slope (y : Slate b.page K) (n) :
    q.slip n y = y + n • (q.slip 1 y - y) := by
  funext r i
  simp only [Shear.slip, Slate.shift_apply, Shear.ray_apply, Pi.smul_apply, Pi.sub_apply,
    Pi.add_apply, one_mul, add_sub_cancel_left, smul_eq_mul]
  split
  · rw [mul_assoc]
  · rw [mul_zero]

lemma shave_owned (n) (own : y.Owned job) : (q.slip n y).Owned job := by
  intro r ne
  apply own
  intro z
  apply ne
  rw [Shear.slip, Slate.shift_apply, z, map_zero]

lemma slope_price {x} (p : Price x y) : Price x (q.slip 1 y - y) := by
  intro r i
  rw [Pi.sub_apply, Pi.sub_apply, Shear.slip, Slate.shift_apply, Shear.ray_apply, one_mul,
    add_sub_cancel_left]
  split
  · rcases q.dir_mem r.node.job with h|h|h
    · rw [h, zero_mul]; exact .zero
    · rw [h, one_mul]; exact p r _
    · rw [h, neg_one_mul]; exact (p r _).neg
  · exact .zero

variable [Wire] (k : Stem a)

lemma page (n) : (k.shift q n).page = q.slip n k.page :=
  (Shear.knotShift.put _ _ _).symm

lemma slide (n) (yr : Shear.Young k.page) :
    (k.shift q n).word = q.slide n k.word := by
  have s := q.slide_wire n (a.lane k.c k.job) yr 0
  rw [add_zero, map_zero, mul_zero, map_zero, add_zero, add_zero] at s
  rw [← page] at s
  exact s.symm

lemma aim_word (yr : Shear.YoungRay k.r) (ne : q.a k.word ≠ 0) :
    ∃ t, k.job = .cut t ∧ q.hue = t.hue ∧ q.pool = t.pool := by
  refine aim _ (fun z => ne ?_)
  rw [Stem.word, q.a_rect (yr.put k.x) rfl, Stem.page, sub_self, map_zero, zero_add, q.bond_put _ yr]
  rw [z, zero_mul, ite_self]

end

section
variable [Wire] (q : Shear b.page)

lemma royalty_slide (k : Stem j.a) (n) (yr : Shear.YoungRay k.r) :
    royalty j (Slate.copy (k.shift q n).page) k.job =
      royalty j (Slate.copy k.page) k.job + n * q.a k.word * j.g.pool q.pool := by
  change royalty j (k.shift q n).word.2 k.job = royalty j k.word.2 k.job + _
  rw [slide q k n (yr.put _)]
  by_cases z : q.a k.word = 0
  · rw [Shear.slide_apply, z, mul_zero, map_zero, add_zero, zero_mul, add_zero]
  obtain ⟨_, job, h, p⟩ := aim_word q k yr z
  rw [job, royalty, royalty, q.mask_slide, ite_eq_left h.symm, add_mul, p]

lemma echo_fixed (l : Ticket b.page) (n x) :
    s.program.echo c job (q.slide n l).1.1 x =
    s.program.echo c job l.1.1 x := by
  apply echo_credit
  intro _ f
  exact congrArg₂ (· - ·)
    (q.code_shift_ne n l.1 _ (by simp)).1
    (q.code_shift_ne n l.1 _ (by simp)).1

end

namespace Adapted

variable (A : Adapted s)
include A

def rise (d : SeatPoint) (k : Stem j.a) (q : Shear b.page) : K :=
  j.a.tip A.sprite k.c k.job (q.slip 1 k.page - k.page) (j.beat d) (j.here k.c d)

lemma rise_low (u : s.Speaks d k) (q) : Price (0.1*b.d) (A.rise d k q) := by
  have ow := owned u.entry
  have diff : Slate.Owned (q.slip 1 k.page - k.page) k.job := by
    intro r ne
    by_cases z : k.page r = 0
    · exact shave_owned q 1 ow r (fun e => ne (sub_eq_zero.mpr (e.trans z.symm)))
    exact ow r z
  exact (A.change u.active.slot.works diff).price
    (slope_price q ((A.entry_price u.entry).mono (neg_le_neg A.i43.le)))
    (beat_price j d) _ u.active.slot.window

variable [Wire]

lemma slip (u : s.Speaks d k) (o : s.Open d.2.2) (q n) :
    (k.shift q n).word = q.slide n k.word :=
  slide q k n (A.young u.entry o)

lemma meterFee (u : s.Speaks d k) (o : s.Open d.2.2) (q n)
    (v : s.Speaks d (k.shift q n)) :
    KC.wave (n * q.a k.word * j.g.pool q.pool) * pigment s d (k.shift q n) =
      KC.phase (n * A.rise d k q) * pigment s d k := by
  have yr := A.early_ray u.active o u.hit
  have v' : s.Entry d k.c k.job (k.shift q n).code (k.shift q n).page := v.entry
  have cash : tender b (k.shift q n).page = tender b k.page := by
    rw [page, tender, Shear.slip, Shear.knotShift.cash]
  change _ * paint s k.c _ _ _ = _ * paint s k.c _ _ _
  rw [A.rgba u.entry, A.rgba v', cash, royalty_slide q k n yr,
      show (k.shift q n).code = _ from congrArg Prod.fst (A.slip u o q n), echo_fixed,
      show k.word.1 = k.code from rfl,
      page, slope, tip_add, tip_smul]
  simp only [KC.wave, rise, ← KC.phase_add]
  congr 1
  ring

lemma ruler [ElemTheory] (u : s.Speaks d k) (o : s.Open d.2.2) (q : Shear b.page)
    (width : j.toll q.hue q.tag ≤ 0.1*b.d) :
    ∃ f, Slow (j.toll q.hue q.tag) f ∧ ∀ n ∈ Slow.domain (j.toll q.hue q.tag),
      s.Speaks d (k.shift q n) →
        f n = KC.wave (n * q.a k.word * j.g.pool q.pool) * pigment s d (k.shift q n) := by
  refine ⟨_, ?_, fun _ _ v => (A.meterFee u o q _ v).symm⟩
  refine ⟨_, Hol.mul ?_ (.const _), fun _ _ => rfl⟩
  refine (hol_phase 0).comp (Hol.id.mul (.const _)) ?_
  intro x hx
  change High 0 (x * _ - 0)
  rw [sub_zero]
  simpa only [neg_add_cancel, sub_zero] using
    (mem_disc.mp hx).mul_price ((A.rise_low u q).mono width)

end Adapted

end

/-!
# Advancing a show

Compatibility of calendar slots and masks when the scheduling age increases.
-/

variable {s : Show j} {d : SeatPoint} {c : j.a.Cell} {job : Job b.page}
  {e : Code b.page K} {y : Slate b.page K} {l l' : Ticket b.page}
  {k : Stem j.a} {q : KV 4}

lemma limit (h : Hall j) : KHuge j.g.limit :=
  (khuge_iff h.reg.limit_pos.le).mpr h.reg.growing

lemma hush (h : Hall j) : KHuge j.a.hush :=
  (khuge_iff h.venue.hush_pos.le).mpr h.venue.hush_long

/-- A widening between regular shows. -/
structure Advance (s t : Show j) extends Adapted s where
  dest : t.Sound
  cell : s.cellar = t.cellar
  prog : s.program.Widens t.program s.widths t.widths
  late : s.program.stage = .late → t.program.stage = .late
  hard {X r} : j.soft X r → j.hard s.program.stage X r → j.hard t.program.stage X r

namespace Advance

variable {t : Show j} (B : Advance s t)
include B

abbrev target (B : Advance s t) : Adapted t := B.adapt B.dest

lemma slot (old : s.Active d c job) : t.Active d c job :=
  ⟨old.lit, B.prog.slot old.slot⟩

lemma entry (old : s.Entry d c job e y) : t.Entry d c job e y :=
  ⟨B.slot old.toActive, B.prog.witness B.ok.program B.dest.program B.pos B.hush B.limit old.witness,
    old.wire⟩

lemma light {X g} (old : s.LitUp X g) : t.LitUp X g :=
  ⟨old.soft, fun _ ne =>
    B.hard (old.soft _ fun z => ne (congrArg Prod.fst z)) (old.hard _ ne)⟩

lemma open_rev {X} (o : t.Open X) : s.Open X :=
  o.imp (fun k => mt B.late k) id

lemma budget {g} (old : RawBudget b.f j.g s.program.raw g) :
    RawBudget b.f j.g t.program.raw g :=
  fun r => (old r).mono B.pos B.limit B.ok.program.raw.1 B.dest.program.raw.2 B.prog.raw

lemma cellar (old : s.CellarOK l) : t.CellarOK l :=
  fun _ _ k => old (B.cell.trans k)

lemma admit [Wire] (old : s.Admits d l) (o : s.Open d.2.2 → t.Open d.2.2) :
    t.Admits d l := by
  obtain ⟨_, u, h⟩ := voucher old
  refine B.target.redeem ?_ (fun n => h (mt o n)) (B.budget old.budget)
    (B.light old.light) (B.cellar old.cellar)
  rcases u with z|⟨_, _, u⟩
  · exact .inl z
  · exact slip (B.entry u)

lemma fare (old : s.Fare s.widths k) : t.Fare t.widths k :=
  ⟨B.budget old.budget, B.cellar old.cellar, fun sh hp => B.light (old.light sh hp),
   old.bill.mono (neg_le_neg B.prog.widths.time), False.elim⟩

lemma call [ElemTheory] {F} (old : s.Call F) : t.Call F :=
  ⟨B.prog.setUp B.ok.program B.dest.program B.pos B.hush B.limit old.setUp,
    fun ne => B.fare (old.fare ne)⟩

lemma contract [ElemTheory] {F} (old : s.Contract F) : t.Contract F :=
  ⟨B.call old.call, fun h => old.sample (B.cell.trans h)⟩

lemma pose {p} (u : t.ZoomPose t.day p) : s.ZoomPose s.day p := by
  obtain ⟨_, _, _, probe, a, m, r⟩ := u
  have x := B.prog.widths.x
  have τ := B.prog.widths.time
  refine ⟨_, _, _, probe.mono ?_ rfl probe.zone, a, fun _ ht => High.mono (m ht) x, r⟩
  exact ⟨τ, τ, add_le_add le_rfl x, id⟩

omit B in
lemma empty (z : l.1 = 0) : t.dye d l = s.dye d l := by
  simp only [Show.dye, Show.dyeE, z, wage_zero]

/-- Released echo charge. -/
def release (s t : Show j) (c : j.a.Cell) (job) (e : Code b.page K) (q) :=
  KC.wave (s.program.echo c job e.1 q - t.program.echo c job e.1 q)

lemma dye (old : s.Active d c job) (hq : Box j c d q) (l) :
    t.dye d l = release s t c job l.1 q * s.dye d l := by
  rw [Show.dye, Show.dye, ← mul_assoc]
  congr 1
  rw [Show.dyeE, Show.dyeE, B.wage old, B.target.wage (B.slot old),
      Program.wage, Program.wage, B.echo_box hq, B.target.echo_box hq,
      release, KC.wave, ← KC.phase_add]
  congr 1
  ring

variable [Wire]

omit B in
lemma release_slide (x : Shear b.page) (n) :
    release s t c job (x.slide n l).1 q = release s t c job l.1 q := by
  rw [release, echo_fixed, echo_fixed]; rfl

variable [ElemTheory]

lemma release_arc (u : s.Entry d c job e y)
    {p r} (g : Gallery j t.widths t.x c p r) :
    Arc fun z => release s t c job e (r z) := by
  by_cases eq : s.program.delay job = t.program.delay job
  · simp only [release, echo, eq, sub_self]
    exact .const _
  have get (r) : Price (-t.x) (e.1 r (job.date, .echo)) :=
    B.prog.expires (funded_e u r) eq
  have w (P : Program j.a) : Arc fun z => KC.wave (-P.echo c job e.1 (r z)) :=
    echo_wave P B.toHall u.slot.works g.arc (fun _ ht => g.cost.spatial ht)
      (fun _ _ => (get _).sub (get _))
  exact ((arc_conj (w s.program)).mul (w t.program)).congr fun _ _ => by
    beta_reduce; rw [KC.conj_wave, neg_neg, ← KC.wave_add, ← sub_eq_add_neg]; rfl

variable [Size] [Socket] {F : Film b.page} (hf : s.canvas.Holds F)
include hf

omit [ElemTheory] in
lemma probe (x : Shear b.page) (o : t.Open d.2.2) (ready : t.cellar = none) :
    (t.probe x d).Tunes (fun _ => seat F) := by
  intro l hl
  have test : s.probe x d ∈ s.canvas.scans := .inr ⟨B.cell.trans ready, x, d, B.open_rev o, rfl⟩
  have old : Slow (j.toll x.hue x.tag) (fun n =>
      KC.wave (n * x.cost j.g l) * s.dye d (x.slide n l) * seat F d (x.slide n l)) :=
    hf.tunes test l hl
  change Slow _ (fun n =>
    KC.wave (n * x.cost j.g l) * t.dye d (x.slide n l) * seat F d (x.slide n l))
  by_cases active : ∃ c job, s.Active d c job
  · obtain ⟨c, job, u⟩ := active
    obtain ⟨q, k⟩ := B.exists_box u
    refine ((Slow.const (release s t c job l.1 q)).mul old).congr fun n _ => ?_
    beta_reduce
    rw [B.dye u k, release_slide, ← mul_assoc, mul_left_comm (release ..)]
  refine old.congr fun n hn => ?_
  beta_reduce
  by_cases z : seat F d (x.slide n l) = 0
  · rw [z, mul_zero, mul_zero]
  have ok : s.Admits d (x.slide n l) :=
    hf.carries (x.int_slide hn.1 hl) z
  rw [empty (t := t) (s := s)]
  by_contra ne
  obtain ⟨_, _, _, u⟩ := ok.entry ne
  exact active ⟨_, _, u.toActive⟩

lemma motion {p} (pose : t.ZoomPose t.day p) :
    (t.motion p).Tunes (fun _ => seat F) := by
  intro l hl
  have test : s.motion p ∈ s.canvas.scans :=
    .inl ⟨p, ⟨_, rfl, B.pose pose⟩, rfl⟩
  have old : Arc (fun z => s.dye (p z) l * seat F (p z) l) := hf.tunes test l hl
  change Arc fun z => t.dye (p z) l * seat F (p z) l
  by_cases zero : l.1 = 0
  · simpa only [empty (t := t) (s := s) zero]
  by_cases ne : ∃ z ∈ delta, seat F (p z) l ≠ 0
  · obtain ⟨z, hz, nz⟩ := ne
    have ok : s.Admits (p z) l := hf.carries hl nz
    obtain ⟨_, _, _, u⟩ := ok.entry zero
    obtain ⟨_, g⟩ := B.target.pose_day pose hz (B.slot u.toActive)
    refine ((B.release_arc u g).mul old).congr fun z' hz' => ?_
    have active := g.cost.active B.ok hz hz' u.toActive
    beta_reduce
    rw [B.dye active (g.see hz'), mul_assoc]
  push Not at ne
  exact old.congr fun z hz => by beta_reduce; rw [ne z hz, mul_zero, mul_zero]

lemma canvas (suffix : s.program.stage ≠ .late →
    ∀ d l, ¬ t.Open d.2.2 → CartInt l → seat F d l ≠ 0 → t.Admits d l) :
    t.canvas.Holds F where
  regular := hf.regular
  carries {d l} hl ne := by
    by_cases o : s.Open d.2.2 → t.Open d.2.2
    · exact B.admit (hf.carries hl ne) o
    push Not at o
    exact suffix (o.1.resolve_right (fun h => o.2 (.inr h))) d l o.2 hl ne
  tunes := by
    rintro _ (⟨_, ⟨_, rfl, pose⟩, rfl⟩ | ⟨ready, x, _, o, rfl⟩)
    · exact B.motion hf pose
    · exact B.probe hf x o ready
  dry := hf.dry

end Advance
/-! ## Fresh head shifts

Here a fresh head shift will mean any tagged shift from head digits
that skips the first date of cut jobs. This suffices for the exact
speaker fee identity, even without restrictions on the sweep index.
-/

section
variable [Wire] {m : Menu} (z : Date m) (h : Job m → Tag → K) (y : Slate m K)

def Fresh (z : Date m) (h : Job m → Tag → K) : Prop :=
  z = 0 → ∀ t, h (.cut t) = 0

lemma head_shift : Wiring.Shift z .head :=
  Wire.law.shift z (.inl rfl)

omit [Wire] in
lemma at_shift (r) (i) (off : tagAt z i = none) :
    Slate.shift z .head h y r i = y r i := by
  change _ + r.cap (Chit.bump z .head _ (y r)) i = _
  rw [Ray.cap_at]
  split
  · change _ + (tagAt z i).elim 0 _ = _
    rw [off]
    exact add_zero _
  · exact add_zero _

lemma cut_shift (fresh : Fresh z h) (t d) :
    Slate.cut t (Slate.shift z .head h y) (0, d) = Slate.cut t y (0, d) := by
  apply sub_eq_zero.mp
  change (Slate.cut t _ - Slate.cut t _) _ = _
  rw [← map_sub]
  change (∑ e : Bool, tap _ ((Node.root (.cut t)).ask e)) _ = 0
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun e _ => AddSubgroup.mem_bot.mp
    (Wire.law.tap_ok.band _ _ _ _ fun r (j : r.node.job = .cut t) _ =>
      AddSubgroup.mem_bot.mpr (sub_eq_zero.mpr ?_))
  by_cases date : z = 0
  · rw [Slate.shift_apply, j, fresh date, (head_shift z).ray_zero]
  exact at_shift z h y _ _ (by cases d <;> simp [tagAt, Ne.symm date])

lemma copy_shift (fresh : Fresh z h) :
    Slate.copy (Slate.shift z .head h y) = Slate.copy y := by
  simp only [Slate.copy, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases j with
  | cut t =>
    simp only [Job.copy, LinearMap.comp_apply]
    congr 1
    simp only [Target.copy, LinearMap.coe_mk, AddHom.coe_mk, cut_shift z h y fresh]
  | _ => rfl

end

namespace Adapted

variable (A : Adapted s)
include A

omit A in
lemma theme_sub (y y' ξ p) :
    j.a.theme c (y-y') ξ p = j.a.theme c y ξ p - j.a.theme c y' ξ p :=
  eq_sub_of_add_eq (by rw [← theme_add, sub_add_cancel])

variable [Wire]

lemma paint_congr {e' y'} (u : s.Entry d c job e y) (v : s.Entry d c job e' y')
    (copy : Slate.copy y = Slate.copy y')
    (cash : Slate.cash y = Slate.cash y')
    (echo : ∀ q, s.program.echo c job y q = s.program.echo c job y' q) :
    paint s c d e y = paint s c d e' y' := by
  have one := A.change u.slot.works (owned (u.sub v))
  have eq := one.copy_free (by rw [map_sub, copy, sub_self]) (j.beat d) (j.here c d)
  rw [theme_sub, map_sub, theme_sub, rect_eq u, rect_eq v, map_sub, cash, sub_self, mul_zero,
      Atlas.bar, Touch.Chart.frequency, zero_mul, zero_mul, mul_zero, zero_mul, add_zero] at eq
  change KC.phase (-(s.wage d e)) * j.dyeG d (Slate.copy y) * KC.phase _ =
    KC.phase (-(s.wage d e')) * j.dyeG d (Slate.copy y') * KC.phase _
  rw [mul_right_comm, mul_right_comm _ (j.dyeG d (Slate.copy y')), copy]
  congr 1
  rw [A.wage u.toActive, A.wage v.toActive, Program.wage, Program.wage,
      A.echo_paid u, A.echo_paid v, echo, ← KC.phase_add, ← KC.phase_add]
  congr 1
  linear_combination eq

end Adapted

variable [Wire] (z : Date b.page) (h : Job b.page → Tag → K)

abbrev reshape {a : Atlas b} (k : Stem a) : Stem a :=
  ⟨k.c, k.r, k.r.shift z .head (h k.job) k.x⟩

section

variable {a : Atlas b} (k : Stem a)

lemma reshape_page : (reshape z h k).page = Slate.shift z .head h k.page :=
  ((head_shift z).put ..).symm

lemma reshape_word (fresh : Fresh z h) :
    (reshape z h k).word = (Code.shift z .head h k.word.1, k.word.2) := by
  dsimp only [Stem.word, Stem.code]
  rw [reshape_page, copy_shift z h _ fresh, (head_shift z).through]

end

lemma Adapted.head_paint (A : Adapted s) (fresh : Fresh z h)
    (u : s.Speaks d k) (v : s.Speaks d (reshape z h k)) :
    pigment s d (reshape z h k) = pigment s d k := by
  have e : s.Entry d k.c k.job _ _ := v.entry
  refine A.paint_congr e u.entry ?_ ?_ ?_
  · rw [reshape_page, copy_shift z h _ fresh]
  · rw [reshape_page, (head_shift z).cash]
  rw [reshape_page]
  exact fun _ => echo_credit _ fun _ f => congrArg₂ (· - ·)
    (at_shift z h _ _ _ rfl) (at_shift z h _ _ _ rfl)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Hall
