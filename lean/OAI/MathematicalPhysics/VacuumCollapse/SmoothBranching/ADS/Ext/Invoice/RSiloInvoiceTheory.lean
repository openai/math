module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.RSiloInvoicePremium
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Raid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Program

/-!
# Billing a solve

The bridge from a vertical solve — all the packets at once —
to horizontal comparison between solves.

Take a paid play in a build with zero veil, in a particular
scenario of the build. Require the pen programs to depend on
clocks only through tones (`Toned`). We give a raw invoice for
the solve. The pens account for themselves; if using the guest
or tones, supply receipts using the right pilots and covering
the played seeds.

First a prerequisite: finish the proof of `Guarantee` on the horizontal
side by pen certification. Then the vertical-to-horizontal statement
(`Theory`) and proof.

This works also for the screen calls (without tones).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
# Guarantees from pen certification

We now prove the ledger comparison theorem `Guarantee`. Use the
snapshot guarantees for a pen and the elementary wage accounting.
Check the raw criteria using cleanliness of each recovery step and
stability of comparison regions under movement. This gives the
credentials per panel that the erasing/alignment argument needs.

Also: deduce validity from illumination. This prepares the use in
an actual score.
-/

section

open Set ZoomCalc Pen Score Raw DSL

/-! ## Moving to the sample offset -/

section

open SlotAperture
variable [Zoom]

private theorem cfrac_periodic {x y : K} (h : IntK (x - y)) : cfrac x = cfrac y := by
  have a := (h.add (.floor (y + 1/2))).le_floor_iff (b := x + 1/2)
  have b := ((IntK.floor (x + 1/2)).sub h).le_floor_iff (b := y + 1/2)
  unfold cfrac
  linarith only [a.mpr (by linarith only [K.floor_le (y+1/2)]),
    b.mpr (by linarith only [K.floor_le (x+1/2)])]

private theorem face_periodic {s : Stave K} {e z a} (h : s.Face e z a)
    {y} (hz : IntK (y - z)) :
    s.Face e y a := by
  have d : s.offset y = s.offset z := by
    unfold Stave.offset
    rw [cfrac_periodic (x := y - _) (y := z - _) (by rwa [sub_sub_sub_cancel_right])]
  exact ⟨⟨h.shine, d.symm ▸ h.offset⟩, h.canvas⟩

private theorem hit_periodic {s : Staff} {k} {p : Snap s K} (h : p.Ready k)
    (e) {y z} (hz : IntK (y - z)) (a) :
    (p.stave.wing e).hit y a = (p.stave.wing e).hit z a := by
  rcases h with ⟨_, _, _, _, _, _, v, h, rfl⟩
  have d := ((h.good.stave.legal v).wing e).periods.skew z _ (cartInt_k.mpr hz)
  rw [add_sub_cancel] at d
  rw [Wing.hit, Wing.hit, Wing.enter, Wing.enter, d]

end

variable [Request] [Design] [Forecast] [Press] [Chief] [Pen.Theory]

section

variable [Zoom]
variable {p p' : Panel} {U : Set K4} {q : ℝ}

/-- On an active nib with base nonzero: there is a face through
this point, and, in a solo lane when flaring, we can take this
face at exactly the offset and center where the ink sample is read. -/
theorem Panel.Good.pickup (h : p.Good) {ct cm ch x} {n : Nib p.staff}
    (hn : n.Active) (hb : (p.device.page ct cm ch x n).base ≠ 0) :
    let w := p.snap.stave.wing n.wing
    let g := p.device.page ct cm ch x n
    ∃ z a, p.snap.stave.Face n.wing z a ∧ w.hit z a = x ∧
      (g.flare ≠ 0 → p.staff.solo n.lane = true → g.take = (z, w.chart.pos a)) := by
  intro w g
  have pen := h.ready.static
  obtain ⟨q, fit, live⟩ := pen.foot hn hb
  have hx : w.hit q.z q.a = x := fit.1.symm
  by_cases hs : g.flare ≠ 0 ∧ p.staff.solo n.lane = true
  · have match_ := pen.record hn fit live ch
    have sample : (p.snap.record n.wing n.lane q).take = (q.z, w.chart.pos q.a) := by
      simp only [Snap.record, Snap.sample, ite_eq_left hs.2]
      rfl
    have offset := match_.offset hs.1
    have pos := match_.pos hs.1
    rw [sample] at offset pos
    exact ⟨_, _, face_periodic live.1 offset, (hit_periodic h.ready _ offset _).trans hx,
      fun _ _ => Prod.ext rfl pos⟩
  · exact ⟨_, _, live.1, hx, fun f s => (hs ⟨f, s⟩).elim⟩

/-! ## Wage accounting -/

theorem Panel.Good.fair (h : p.Good) (ct cm ch x) :
    Counter.Fair p.fee (p.device.page ct cm ch x) :=
  fun _ hn =>
    ⟨(h.ready.static.base hn ct cm ch x).mono (neg_le_neg (p.key.mono (by decide))),
     h.ready.static.flare hn ct cm ch x⟩

private theorem hushed_price (h : p.Good) (e : p.Hushed U q) :
    p.ExpensiveOn U q := by
  rintro ct cm ⟨ch, x⟩ hx
  apply (h.fair ct cm ch x).play h.leaflet .zero h.pays
  intro n hn hb
  obtain ⟨_, _, face, hit, pickup⟩ := h.pickup hn hb
  rcases e _ _ _ (hit.symm ▸ hx) face n.lane with high | ⟨muted, price⟩
  · exact .inl high
  · refine .inr ⟨muted, fun flare t => ?_⟩
    have solo := (Bool.and_eq_true _ _ |>.mp muted).1
    rw [pickup flare solo]
    exact price t

private theorem pricing : Pricing where
  cheap h := hushed_price h (.global fun _ => .inl
    (sub_le_sub (Counter.fare_ge ..) le_rfl))
  cheap99 h := hushed_price h (.global fun _ => .inl (Counter.fare_margin ..))
  hushed := hushed_price
  glyph h e _ _ _ _ hx _ hn hb flare t := by
    obtain ⟨_, _, face, hit, pickup⟩ := h.pickup hn hb
    exact e _ _ _ (hit.symm ▸ hx) face _ t _ (pickup flare)
  diff {p p' U q} h h' s e ct cm := by
    rw [s.same_seed.2]
    rintro ⟨ch, x⟩ hx
    have eq : p.staff = p'.staff := congrArg (fun y : Year => Print.staff y.menu) s.year
    exact (h.fair ct cm ch x).play_sub h.leaflet .zero h.pays
      (show p'.ink.Pays p.staff 0 from eq.symm ▸ h'.pays) (e ct cm ch x hx) _

/-! ## Localized comparison and recovery -/

variable {W : World}

/-- All pilots in this panel certified at the snapshot, using
`Roll` for allowed reads. -/
theorem Panel.Good.certified (h : p.Good) :
    p.All fun _ r => Certified p.key p.snap p.snap.Roll r.pilot :=
  let s := h.ready.static
  ⟨s.tile.mono (fun _ _ => False.elim),
   fun ct => (s.mask ct).mono fun _ _ read => ⟨_, read⟩,
   fun ct cm => (s.hard ct cm).mono fun _ _ read => ⟨_, read⟩⟩

omit [Pen.Theory] in
private theorem Panel.Valid.fee (v : p.Valid W) : p.fee ≤ W.w :=
  (p.key.mono (by decide)).trans v.width

omit [Pen.Theory] in
private theorem recInv {n} {r : Receipt (Fin n)} (v : p.Valid W)
    (h : ∀ ⦃t⦄, t ≤ q → ∀ s, r.allow s → Recovers p.key r.pilot U t s) :
    (r.step W).RecInv U q W.w := by
  intro g Y B t vac ht d
  change r.Vac W g Y B at vac
  obtain ⟨s, hs, fp⟩ := vac.fp
  obtain ⟨_, bound⟩ := vac.bound
  exact (h ht s hs.allow vac.gw vac.saneY vac.saneF vac.strict fp vac.symm_B
    ⟨_, priceOn_of_price bound⟩ d).mono (sub_le_sub le_rfl v.fee)

private theorem credentials : Credentials where
  firm v gate := by
    refine v.certified.mono fun n r h => ?_
    obtain ⟨wt, e⟩ := h.contractsOn v.lambda gate.wide (fun _ hx _ => gate.stable hx)
    exact ⟨_, wt, e.weaken v.fee le_rfl e.gain_pos⟩
  recInv v clean := by
    have pen := v.ready.static
    constructor
    · apply recInv v
      intro t _ s hs
      subst s
      exact pen.tile_recovers t clean.wide
    · intro ct
      apply recInv v
      intro t _ s hs
      subst s
      exact pen.mask_recovers ct t clean.wide fun x hx => (clean.pale x hx).clean
    · intro ct cm
      apply recInv v
      intro t ht s hs
      exact pen.hard_recovers clean.wide v.periodic (.zero _) (clean.mono ht).pale hs

/-! ## Validity from illumination -/

theorem Panel.Good.valid (h : p.Good)
    (width : p.w 999000 ≤ W.w) (lambda : Price (-(p.w 0)) W.Λ)
    (ill : p.snap.Illum p.key W.Ω) :
    p.Valid W where
  toGood := h
  width := width
  lambda := lambda
  pilot V k _ vis := by
    refine h.certified.mono fun _ _ cert _ gw _ _ => ?_
    have wide : Avg.Wide (p.w 10) V.Ω :=
      fun z hz _ hy => vis z hz (disc_anti (p.key.mono (by decide)) hy)
    have sec := cert.secures gw wide (ill.mono k.sub)
    have fee : p.fee ≤ V.w := (p.key.mono (by decide)).trans (width.trans k.w)
    exact ⟨_, p.key.pos 0, sec.weaken fee le_rfl⟩

end

theorem makeGuarantee [RawTheory] [SkipTheory] [Avg.PassageTheory] [Peel.DirtyTheory] :
    Guarantee where
  pricing := pricing
  credentials := credentials
  matchBills h := h.propagate credentials

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Invoice.makeGuarantee

end

/-! # The vertical-to-horizontal theorem -/

section

open ZoomCalc Crown Score Pen Set

variable [Request] [Design] [Forecast]

section
variable [Zoom] {p : Plan} {σ β ρ : Type}
variable {a : Agency p σ β ρ}

/-! ## Issuing the receipts -/

/-- Ready to bill the guest. -/
structure Visit.Fits (v : Visit p) (u : User a) (b : Cases β ρ) : Prop where
  pilot (h θ) : (v h).pilot = (u.guest h).line.pilot b θ
  accepts (h) : (v h).Accepts (a.world b) ((u.guest h).single b).play

theorem Visit.Fits.absent {u : User a} {b} {v : Visit p}
    (hn : ¬p.visits) : v.Fits u b :=
  ⟨fun h => (hn h).elim, fun h => (hn h).elim⟩

namespace Riders

variable [Finite σ]

/-- Ready to bill guest and tones. -/
structure Fits (r : Riders p) (u : User a) (k : Plays p σ β ρ) (b : Cases β ρ) :
    Prop where
  guest : Visit.Fits r.guest u b
  pilot (h j θ) : (r.tone h j θ).pilot = ((u.tone h).part j).pilot b θ
  accepts (h j θ) : (r.tone h j θ).Accepts (a.world b)
    (Clocks.focus (p.toneNote h j) (((k b).tone h j).eval a.cap) θ)

theorem Fits.no_tone {r : Riders p} {u : User a} {b}
    (hn : ¬p.rings) (g : Visit.Fits r.guest u b) (k) :
    r.Fits u k b :=
  ⟨g, fun h => (hn h).elim, fun h => (hn h).elim⟩

/-- The whole order to bill, including pens. -/
abbrev issue (r : Riders p) (u : User a) (k : Plays p σ β ρ) (b : Cases β ρ) : Order p :=
  r.order (p.years a.m) (u.tape b) (k b)

end Riders

theorem Visit.Fits.riders [Finite σ] {u : User a} {b} {v : Visit p} (h : v.Fits u b)
    (hn : ¬p.rings) (k) :
    (Riders.quiet hn v).Fits u k b :=
  .no_tone hn h _

/-! ## Billing guarantee -/

variable [Press] [Chief] [Finite σ]

/-- Billing guarantee: a valid order giving an audit at this play,
with additional benefits. Thus we can use horizontal comparison
and recovery lemmas on the solve.

* `h.valid.answer_take h.audit`: get answers at bare cuts.
* `h.valid.lit`: supply further credentials to do premium peeling.
* `h.valid.purified` in the reattachment argument.
-/
structure Statement (u : User a) (k : Plays p σ β ρ) (b : Cases β ρ) (o : Order p) :
    Prop where
  valid : o.Valid (a.world b)
  audit : (u.score b).Audit (u.ink 0 k b) a.cap o.receipts (a.world b)
  fit : o.receipts.Fit (u.lines 0) b (u.ink 0 k b) a.cap (a.world b)
  visible (i θ) : (o.panel i θ).Visible (a.world b)
  tone (h j θ) : (o.tone h j θ).pilot.Firm (a.world b) univ

theorem Statement.ledger_visible {u : User a} {k b o}
    (s : Statement u k b o) (g : ∀ h, (o.guest h).pilot.Lit (a.world b)) (θ) :
    (o.ledger θ).Visible (a.world b) :=
  Order.ledger_visible (fun i => s.visible i θ) g

end

/-- The vertical-to-horizontal theorem. -/
class Theory [Press] [Chief] : Prop where
  statement [Zoom] {p : Plan} {σ β ρ : Type} [Finite σ] [Finite ρ]
    {a : Agency p σ β ρ} {u : User a} {G k b} {r : Riders p} :
    r.Fits u k b → u.Built 0 G → u.Use k → u.Paid k b → Toned (k b) →
    Statement u k b (r.issue u k b)

namespace Riders.Fits
export Invoice.Theory (statement)
end Riders.Fits

/-! ## Screen answer -/

variable [Zoom] {p : Plan} {σ β ρ : Type} {a : Agency p σ β ρ}

/-- Ledger for billing a screen call. -/
abbrev Visit.screenLedger (v : Visit p) (a : Agency p σ β ρ)
    (c : Screenplay p β ρ) (b : Cases β ρ) : Ledger :=
  Ledger.card (p.years a.m) (c.card a b) v

theorem Visit.screenLedger_eq (v : Visit p) (u : User a) (c : Screenplay p β ρ) (b)
    (hn : ¬p.rings) (θ) :
    v.screenLedger a c b = ((Riders.quiet hn v).issue u c.plays b).ledger θ :=
  rfl

omit [Forecast] in
theorem Toned.screen (c : Screenplay p β ρ) (b) :
    Toned (c.plays (σ := σ) b) :=
  fun _ _ _ _ => rfl

variable [Press] [Chief] [Finite σ] [Finite ρ] [Theory]
variable {u : User a} {v : Visit p} {c : Screenplay p β ρ} {G : a.board.Stack} {b : Cases β ρ}

namespace Visit.Fits

variable (h : v.Fits u b) (hn : ¬p.rings) (build : u.Built 0 G)
    (legal : u.Use c.plays) (paid : u.Paid c.plays b)
include h hn build legal paid

theorem statement :
    Statement u c.plays b ((Riders.quiet hn v).issue u c.plays b) :=
  (h.riders hn _).statement build legal paid (.screen c b)

theorem visible (g : ∀ h, (v h).pilot.Lit (a.world b)) :
    (v.screenLedger a c b).Visible (a.world b) :=
  (h.statement hn build legal paid).ledger_visible g 0

/-- The K reply is an answer at the screen ledger. -/
theorem answer [RawTheory] (badged : a.stamps.Badged) :
    Answer (v.screenLedger a c b) (a.world b) (c.bed b)
      (screen hn a.m (c.card a b) (u.tape b).guest (c.bed b)).1
      (screen hn a.m (c.card a b) (u.tape b).guest (c.bed b)).2 := by
  have d : (u.ink 0 c.plays b).base a.cap = c.bed b :=
    (Series.eval_single _ 0 _).trans (ite_eq_left (by simp))
  have s := h.statement hn build legal paid
  have ans := s.valid.answer s.audit hn 0
  rw [d] at ans
  rw [c.screen hn badged]
  exact ans

end Visit.Fits

end

open ZoomCalc Crown Score Pen Set

variable [Request] [Design] [Forecast] [Press] [Chief]

/-! ## Proof -/

section
variable [Zoom]

/-- Although the bill is issued at a fixed cutoff, the play at
any meter depth is acceptable. Due-paying ink suffices. -/
theorem Panel.Good.accepts_hard [Pen.Theory] {p : Panel}
    (h : p.Good) {q : Counter.Meter}
    (hq : q.OK) (year : q.m.Here p.year)
    (pays : p.ink.Pays p.staff q.m.z.netDues)
    (Λ Ω ct cm) :
    (p.hard ct cm).Accepts (q.world Λ Ω)
      (p.device.play ct cm 0 p.drum p.ink q.m.y.depth) where
  allow := Pen.Device.Well.play ..
  price := fun ⟨ch, x⟩ =>
    (h.fair ct cm ch x).play_tail h.leaflet .zero hq year pays le_rfl
      (hq.mileage.tests year)

theorem Panel.accepts_tile (p : Panel) (W) : p.tile.Accepts W 0 :=
  ⟨rfl, Price.zero.sub Price.zero⟩

theorem Panel.accepts_mask (p : Panel) (W ct) : (p.mask ct).Accepts W 0 :=
  ⟨rfl, Price.zero.sub Price.zero⟩

variable {p : Plan} {σ β ρ : Type} [Finite σ] [Finite ρ]
variable {a : Agency p σ β ρ}

/-! ### Panel credentials in the scenario -/

theorem Panel.of_approved [Pen.Theory] (ap : a.Approved) (b) (i : p.Leaf)
    {ink} (period : (a.snap i b).Periodic ink)
    (pay : ink.Pays (i.staff a.m) 0) :
    let P : Panel := ⟨i.year a.m, i.cell, a.terrain.stage b i, ink⟩
    P.Valid (a.world b) ∧ P.Visible (a.world b) := by
  intro P
  have license := ap.licensed
  have good : P.Good := ⟨license.firm.leaflet i, ap.ready i b, period, pay⟩
  have aperture := license.aperture
  exact ⟨good.valid
    ((license.key_w i _).trans a.meter.w_le)
    (license.lambda.mono (neg_nonpos.mpr (P.key.pos 0).le))
    (ap.illum i b),
    fun z hz => (disc_anti (aperture.entry i)).trans (aperture.ports.wide b z hz)⟩

/-! ### Checking receipts in the order -/

variable {u : User a} {G : a.board.Stack} {k : Plays p σ β ρ}
variable {b : Cases β ρ} {r : Riders p}

namespace Riders.Fits

local notation "W" => a.world b
local notation "o" => r.issue u k b

private theorem panels [Pen.Theory] (build : u.Built 0 G) (legal : u.Use k)
    (paid : u.Paid k b) (r : Riders p) (i θ) :
    ((r.issue u k b).panel i θ).Valid W ∧ ((r.issue u k b).panel i θ).Visible W :=
  Panel.of_approved build.approved b i ((legal.pen i).periodic b θ)
    fun _ _ _ _ => (paid.deposit.pen i θ ..).mono a.meter.net_pos.le

omit [Finite ρ] in
private theorem pilot_receipts (h : r.Fits u k b) (x θ) :
    ((o).receipts x θ).pilot = (u.lines 0 x).pilot b θ := by
  cases x using p.noteCases with
  | pen i j =>
    rw [Order.receipts_pen, User.pilot_pen]
    rcases show j = 0 ∨ j = 1 ∨ j = 2 from by omega with rfl | rfl | rfl <;> rfl
  | guest => rw [Order.receipts_guest, User.lines_guest]; exact h.guest.pilot ..
  | tone => rw [Order.receipts_tone, User.lines_tone]; exact h.pilot ..

omit [Finite ρ] in
private theorem firm_receipts (h : r.Fits u k b) (build : u.Built 0 G) (x θ) :
    ((o).receipts x θ).pilot.Firm W univ := by
  rw [h.pilot_receipts x θ]
  exact ((build.stack.chain.fit x.packet x.idx).ok b θ).firm a.meter.w_le

/-! ### Acceptance -/

private theorem pen_accepts [Pen.Theory] (build : u.Built 0 G) (legal : u.Use k)
    (paid : u.Paid k b) (toned : Toned (k b)) (i : p.Leaf) (j : Fin 3) (θ) :
    ((o).receipts (i.seat.note j) θ).Accepts W
      ((u.ink 0 k b).offer a.cap (i.seat.note j) θ) := by
  have license := build.licensed
  erw [Order.receipts_pen, Score.Ink.offer, User.ink, Tape.seed_pen, Device.seed]
  rcases show j = 0 ∨ j = 1 ∨ j = 2 from by omega with rfl | rfl | rfl
  · erw [ite_eq_left rfl, Device.focus_eval_hardSeed _ _ _ _ _ _ (license.stamps.pen i)]
    · exact (panels build legal paid r i θ).1.toGood.accepts_hard license.meter.ok
        (i.here _) (paid.deposit.pen i θ) ..
    · exact fun _ => .refl _
    · intro c
      rw [toned i _ _ (p.together_update (p.pen_bare i) θ c)]
      exact .refl _ _
  · rw [ite_eq_right (by decide), Series.eval_zero, Clocks.focus_zero]
    exact Panel.accepts_mask ..
  · rw [ite_eq_right (by decide), Series.eval_zero, Clocks.focus_zero]
    exact Panel.accepts_tile ..

variable [Pen.Theory]

private theorem fit (h : r.Fits u k b) (build : u.Built 0 G) (legal : u.Use k)
    (paid : u.Paid k b) (toned : Toned (k b)) :
    (o).receipts.Fit (u.lines 0) b (u.ink 0 k b) a.cap W where
  pilot := h.pilot_receipts
  accepts x θ := by
    cases x using p.noteCases with
    | pen => exact pen_accepts build legal paid toned ..
    | guest =>
      have pos : 0 < a.cap := a.m.y.menu.pos (by decide +kernel)
      rw [Order.receipts_guest, Score.Ink.offer, User.seed_guest, Agency.Guest.thread,
        Single.focus_eval_thread _ _ _ _ pos]
      exact h.guest.accepts _
    | tone =>
      rw [Order.receipts_tone, Score.Ink.offer, User.seed_tone]
      exact h.accepts ..

/-! ### Apply the rating -/

private theorem finish [Crown.Performance] (h : r.Fits u k b)
    (build : u.Built 0 G) (legal : u.Use k) (paid : u.Paid k b) (toned : Toned (k b)) :
    Statement u k b o where
  valid := {
    stable := toned.stable r _ _
    panel := fun i θ => (panels build legal paid r i θ).1
    guest := fun g => by
      have e := h.firm_receipts build (p.guestNote g) 0
      rwa [Order.receipts_guest] at e }
  audit := build.rated.audit legal paid (h.fit build legal paid toned)
  fit := h.fit build legal paid toned
  visible i θ := (panels build legal paid r i θ).2
  tone g j θ := by
    have e := h.firm_receipts build (p.toneNote g j) θ
    rwa [Order.receipts_tone] at e

end Riders.Fits

end

theorem makeTheory [Crown.Performance] [Pen.Theory] : Theory where
  statement := Riders.Fits.finish

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Invoice.makeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice
