module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider.Track
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Solve.Finisher
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout.Track
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.StressBadge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.ED.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Solve.Bills
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Closing the low return equations

Cf. ADS demit. At this stage we have a licensed family of sweeps to
work with. We show how to solve **all** the returns of a sweep in
one Picard system.

* Configure the equations from the Ward balance decoder and the
  score recipes, simultaneously with the transaction launches that
  give the desired ticket profiles. Choose the polar kit at a given
  final layout (not on varying control inputs); in particular it
  applies over all the Ward primaries.
* On these launches the stress findings and polar guarantee give
  the source profile tests used for the direct scores.
* Combined score a near-identity provided we have probe tuning. Thus
  solve the system; then cash in all the returns.
* Choose the final layout. The idle detuner launches, the only
  shooting data seen in the degrees needed for the tuning, are the
  same before and after the glider choice. The tuning applies on the
  whole state space.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Solve

set_option autoImplicit false
noncomputable section
open scoped XPay

section

open ZoomCalc Wave Stress Polar Glider Spool Fees

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway}

/-! ## From a flat primary to a lit kit

Translate to the normalizations of the stress analysis.
-/

abbrev unitPin (f : Gateway) : K := mon f.c.p0 * f.c.primer

lemma ref_value (f : Gateway) :
    unitPin f ≠ 0 ∧ Price (f.c.p0 + 0.995 * priceKey f) (unitPin f) := by
  let h := (ExactPrice.mon f.c.p0).mul <|
    ((ExactPrice.mon f.c.twistFee).mul (ExactPrice.mon (-f.c.ω))).div
      ((ExactPrice.mon (-(f.c.ω * ADS.c 25))).mul ((ExactPrice.mon f.c.dWidth).pow 3))
  exact ⟨h.low.ne_zero, h.price.mono (by unfold priceKey; xpay f.c.y.pos [])⟩

def adjust (a : Rail f) (j : f.Glider) : Rhythm :=
  (unitPin f)⁻¹ • a.pin j

lemma changed {a : Rail f} (h : FlatPin f a.pin) (j w) :
    Price (f.c.ω * 1e-9) (adjust a j w - 1) := by
  have re : ((a.pin j w).re : KC) = a.pin j w := KC.ext (by simp) (by simp [h.real])
  have p : Price _ (((a.pin j w).re / unitPin f - 1 : K) : KC) := (h.flat j w).ofK
  rw [div_eq_inv_mul, KC.ofK_sub, KC.ofK_mul, re, KC.ofK_one] at p
  rw [adjust, Pi.smul_apply, Algebra.smul_def]
  exact p

lemma adjust_pin {a : Rail f} (h : FlatPin f a.pin) (ha : a.Funded) (q : Book f) :
    Pin q (adjust a) (core q a) where
  lifts := (LiftsOn.const ((unitPin f)⁻¹)).smul ha.lift_pin
  beats j := {
    regular := ⟨(LiftsOn.const ((unitPin f)⁻¹)).smul (ha.pin j).regular.lifts,
      fun w => (Hol.const ((unitPin f)⁻¹)).smul ((ha.pin j).regular.hol w)⟩
    deck := fun hy w => congrArg ((unitPin f)⁻¹ • ·) ((ha.pin j).deck hy w) }
  flat := changed h
  wave j := by
    have : f.c.primer * (unitPin f)⁻¹ = mon (-f.c.p0) := by
      rw [← div_eq_mul_inv, div_eq_iff (ref_value f).1, mon_neg, unitPin,
        inv_mul_cancel_left₀ (mon_pos _).ne']
    rw [adjust, smul_smul, this]
    rfl
  neg _ := rfl

lemma pin_price {a : Rail f} (h : FlatPin f a.pin) :
    Price (f.c.p0 + 0.995 * priceKey f) a.pin := by
  intro j w
  have p : Price 0 (adjust a j w) := by
    simpa only [sub_add_cancel] using
      ((changed h j w).mono (by xpay f.c.y.pos [] : 0 ≤ f.c.ω * 1e-9)).add Price.one
  have v := (ref_value f).2.smul p
  rwa [add_zero, adjust, Pi.smul_apply, smul_inv_smul₀ (ref_value f).1] at v

lemma lit {k : Kit f} {q : Book f} (fires : k.Fires q)
    {a : Rail f} (h : FlatPin f a.pin) (ha : a.Funded) :
    ∃ g, Focused q a g ∧ k.Lit q g := by
  obtain ⟨g, shield, lit⟩ := fires (n := f.c.m.v 241.35)
    (f.c.m.pos (by decide +kernel)) (adjust_pin h ha q)
  exact ⟨_, ⟨pin_price h, shield⟩, lit⟩

/-! ## Ink recipes -/

def launch (k : Kit f) (x : State f) : Launch f
  | true => Canvas.paint f (ink k x)
  | false => star (Canvas.paint f (ink k x))

variable {k : Kit f} {x : State f}
  (v : f.c.Valid) (win : f.Won) (ok : k.Good) (hx : Admissible f x)

section
variable [IntegrationTheory] [GenericTheory] [ElemTheory]
include v win ok hx

lemma fired {a : Rail f} (e : a.shoot = Canvas.shoot (ink k x)) :
    Fired a Token.gross (launch k x) where
  pin := rfl
  price := by
    have p := (ink_ok v win ok hx).price win (tools v win)
    rintro (_|_)
    · exact fun l z => ((p.apply l).apply z).conj
    exact p
  neg := rfl
  shoot l z := by
    rw [e]
    ext i : 1
    fin_cases i
    · simp [Canvas.shoot, Algebra.smul_def, launch]
      rw [← mul_assoc, ← KC.ofK_mul, ← mon_add, neg_add_cancel, mon_zero, KC.ofK_one, one_mul]
    · simp [Canvas.shoot]

variable [ArcTheory]

lemma positive {τ z} (m : market f τ z) (p : f.Precise τ z.2.1) :
    Price (f.c.ω * 1e-10) (productAt (launch k x) true τ z - ink k x τ (z.1, z.2.2)) :=
  ((ink_ok v win ok hx).meet win (tools v win) z.1 m.1 p).mono (by xpay f.c.y.pos [])

lemma askD (j z) :
    k.AskD (launch k x) j z (mapD k x (f.c.slowAngle z.1)) where
  price := mapD_price win ok hx _
  request d b _ _ _ p m := by
    have h := positive v win ok hx m p
    cases b
    · simpa [productAt, launch, ink, Kit.requestD] using h.conj
    exact h

lemma askE (t n z) (act : Stress.active f z) (here : f.road.InHalf (f.half t) z.2.1)
    (inner : whereE f t (z.1,z.2.2)) (s) (hs : Seats f t n z.2.2 s) :
    k.AskE (launch k x) t n z (mapE k x (z.1, z.2.2)) s :=
  ⟨act, here, inner, hs, mapE_price ok hx _, fun _ _ _ p m => positive v win ok hx m p⟩

end

/-! ## Putting together the stress law and lit kit -/

lemma spare (c : Chance) : far c ≤ rate c + 10*c.ω := by xpay c.y.pos []

section
variable [IntegrationTheory] [GenericTheory] [ElemTheory] [ArcTheory]
variable {q : Book f} {g : Glass f} (light : k.Lit q g)
variable {u : Bid f} {S b : GLine} (e : Set.EqOn b S f.bench)

include v win ok hx light e

lemma patternD {j} (law : u.Law g (.det j) (launch k x) S)
    (cash : Price (-(surplus f.c)) b) :
    PatternD q k j b x where
  cash := cash
  main z stripe := by
    rw [heard, e (active_core v win stripe)]
    have h := (light.det law (askD v win ok hx j z)).leading.re
    simpa [testedD] using h
  tiny z stripe strip := by
    rw [heard, e (active_core v win stripe)]
    exact ((light.det law (askD v win ok hx j z)).tiny
      (fun h => strip h.2)).re.mono (spare f.c)
end

lemma inner_of_ne {t n} {b : GLine} (hb : ED.Input f.road (sound f t n) f.c.wall b 0)
    {z} (hz : b z ≠ 0) : whereE f t (z.1,z.2.2) :=
  (hb.bed.live hz).inner (i := f.carrier t) (by
    rw [sound, Road.code_note, Register.Label.E_note, Finsupp.single_eq_same]
    omega)

section
variable {t : f.Target} {n : Banner f} {b : GLine}
include win

include v in
/-- Feed the returned stress profile into the sparse forcing test,
including where there's no active-carrier transaction. -/
lemma patternE_of_return (hb : ED.Input f.road (sound f t n) f.c.wall b 0)
    (readback : ∀ (z : Place), Stress.active f z → f.road.InHalf (f.half t) z.2.1 →
      whereE f t (z.1,z.2.2) → ∀ s, Seats f t n z.2.2 s →
        k.ReturnE t n z (mapE k x (z.1,z.2.2)) s (b z)) :
    PatternE k t n b x := by
  have get {z} (act : Stress.active f z) (here : f.road.InHalf (f.half t) z.2.1)
      (h : whereE f t (z.1,z.2.2)) : ∃ s, k.ReturnE t n z (mapE k x (z.1,z.2.2)) s (b z) := by
    obtain ⟨s, hs, -⟩ := win.banners.cover t n _ _ h.outer
    exact ⟨s, readback z act here h _ hs⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro z act here
    rcases eq_or_ne (b z) 0 with h|h
    · rw [h]; exact Price.zero
    obtain ⟨_, r⟩ := get act here (inner_of_ne hb h)
    exact r.price.mono (by xpay f.c.y.pos [])
  · intro z act here
    rcases eq_or_ne (b z) 0 with h|h
    · simp [h, EE.pair]
    obtain ⟨_, r⟩ := get act here (inner_of_ne hb h)
    exact r.weak.mono (by xpay f.c.y.pos [])
  · intro half z act rear
    rcases eq_or_ne (b z) 0 with h|h
    · rw [h]; exact Price.zero
    have here : f.road.InHalf (f.half t) z.2.1 := by
      rw [half]
      exact Or.inl ((le_add_of_nonneg_right (mon_pos _).le).trans rear)
    obtain ⟨_, r⟩ := get act here (inner_of_ne hb h)
    have off : ¬Price 0 (f.across (dock f t) z.2.1) := by
      intro p
      have lo : mon f.c.spreadRate ≤ z.2.1 - f.center :=
        le_sub_iff_add_le'.mpr rear
      exact lo.not_gt ((le_abs_self _).trans_lt (spread v win p).abs_lt_mon)
    exact (r.tiny off).mono (by xpay f.c.y.pos [])
  · intro z act here inner _ s hs
    exact (readback z act here inner s hs).leading
  · intro z act here inner off
    obtain ⟨_, r⟩ := get act here inner
    exact (r.faint off).mono (spare _)

end

/-! ## Rates of return from the findings -/

variable {q : Book f}

section
variable {z : Year} {σ : Type} [Finite σ] {txn : Set σ} {Λp : KC}
  {s : Sheet f σ} {a : Rail f} {g : Glass f}

lemma bid (found : Findings s z.depth q a) (focus : Focused q a g)
    (fire : Fired a Token.gross (launch k x)) (t : Ticket f)
    (ht : (t.degree (σ := σ)).size ≤ z.depth) :
    ∃ u : Bid f, u.Law g t (launch k x)
      (refund (gross (t.degree (σ := σ))) • s.sl t.degree t.label) := by
  rw [refund, KC.ofK, IsScalarTower.algebraMap_smul]
  exact found.bid focus fire t ht

variable [IntegrationTheory] [GenericTheory] [ElemTheory] [ArcTheory]

include ok hx

lemma return_rates [FourierTheory] [ED.Theory]
    (economy : Economy z txn Λp q s a) (found : Findings s z.depth q a)
    (listen : q.Audible) (shoot : a.shoot = Canvas.shoot (ink k x))
    (focus : Focused q a g) (light : k.Lit q g) :
    Price (gain f.c) (valueD q (rawD s z.depth) - x.2.1) ∧
    Price (gain f.c) (valueE f x.1 (rawE s z.depth) - x.1) := by
  have valid := economy.v
  have won := economy.win
  have fire := fired valid won ok hx shoot
  refine ⟨economy.rateD ok listen ?_, economy.rateE ok hx.toValid ?_⟩
  · intro j b hb e
    obtain ⟨u, law⟩ := bid found focus fire (.det j) (size_det_le f.c z)
    rw [show gross ((Ticket.det j).degree (σ := σ)) = _ from gross_dDt] at law
    exact patternD valid won ok hx light e law hb
  · intro t n hn b hb e
    refine ⟨ED.Theory.ears economy.ready.prepped.usable (pure ..) hb,
      patternE_of_return valid won hb ?_⟩
    obtain ⟨u, law⟩ := bid found focus fire (.emit t n) (economy.sizeE t hn)
    rw [show gross ((Ticket.emit t n).degree (σ := σ)) = _ from gross_dEm ..] at law
    intro z act here inner cells seats
    rw [e act]
    exact light.emit law (askE valid won ok hx t n z act here inner cells seats)

end

end

section

open ZoomCalc Wave Glider Polar

variable [Request] [Design] [Forecast] [Zoom]
  {b : Pict.House} {u : Fan.Ash b.active} {f : Gateway}

/-! ## A final layout

Start with provisional layout and the sweep with our fixed
detuner-idle launches. This suffices to tune a probe family of
returns at the final layout. Crucial that this tuning guarantee
only needs
* reality of final pins;
* agreement on certain degrees (`Sheet.AccordDet`) which follows
  since the final idle launches won't change.
-/

def Calibrated (w : Sweep b f) : Prop :=
  ∀ {a : Rail f}, a.Funded → Fixed a → FlatPin f a.pin →
    Tuned (w.sheet a) b.blank.cap

section
variable [J.Ray.Rule]
variable {L : Supply b} (lic : License b u L)
include lic

lemma calibrated [Layout.Track] [Glider.Track] (prepared : Prepared b.c) :
    ∃ (f : Gateway) (q : Book f),
      Complete f b.lamP q ∧ (L f q).Valid u q ∧ Calibrated (L f q) := by
  have valid := lic.dusk.lawful.chance
  obtain ⟨H, -, choose⟩ := Glider.Track.emit b.c valid prepared b.lamP lic.dusk.lamPocket_price
  obtain ⟨r, chance, ext, good, commissions⟩ := Layout.Track.build valid lic.dusk.ash.external H
  obtain ⟨g, e, q, done, use⟩ := choose r chance good commissions
  let f : Gateway := ⟨r, g, e⟩
  have h : (L f q).Valid u q := lic.valid ⟨chance, ext⟩ done.won done.ok
  obtain ⟨a, fix, pay⟩ := rig_zero h.prepped.usable.valid done.won
  obtain ⟨g', e', q', done', tune⟩ := use _ _ _ (h.printed pay).ready
  have h' : (L (f.reload g' e') q').Valid u q' :=
    lic.valid ⟨chance, ext⟩ done'.won done'.ok
  refine ⟨_, _, done', h', ?_⟩
  intro a' pay' fix' flat
  refine tune _ _ (h'.printed pay').ready (lic.accord h h' pay pay' ?_) flat.real
  intro l det
  exact funext fun z => (fix l det z).trans (fix' l det z).symm

end

/-! ## Simultaneous score -/

variable (w : Sweep b f) (q : Book f) (k : Kit f) (D : Ward.Decoder f)

/-- Staged launches plus the shooting commands from the kit. -/
def rail (x : State f) : Rail f :=
  rig (D.cast x.2.2) (ink k x)

lemma matched (x : State f) : D.Match x.2.2 (rail k D x) := ⟨rfl, rfl⟩

def score (x : State f) : State f :=
  let a := rail k D x
  (valueE f x.1 (rawE (w.sheet a) b.blank.cap),
   valueD q (rawD (w.sheet a) b.blank.cap), D.score x.2.2 a)

variable (u) in
structure Setting : Prop where
  good : w.Valid u q
  calibrated : Calibrated w
  listen : q.Audible
  kit : k.Good
  fires : k.Fires q
  decoder : D.Valid

variable {w q k D}

namespace Setting

variable (c : Setting u w q k D)
include c

lemma v : f.c.Valid := c.good.prepped.usable.valid
lemma depth : b.blank.cap = b.z.year.depth := c.good.dusk.lawful.valid.blank.cap

lemma flat {x} (hx : Admissible f x) : FlatPin f (rail k D x).pin :=
  c.decoder.pin hx.ward hx.price.snd.snd

variable [IntegrationTheory] [GenericTheory] [ElemTheory]

lemma path {x} (hx : Path f x) : Rail.Ready (fun t => rail k D (x t)) :=
  rig_ready c.v c.good.won (c.decoder.cast hx.ward)
    (fun t => ink_ok c.v c.good.won c.kit (hx.here t)) (lift_ink c.good.won c.kit hx)
    (fun t => hol_ink (hx.hol t))

lemma funded {x} (hx : Admissible f x) : (rail k D x).Funded := (c.path hx.path).funded 0

lemma valid {x} (hx : Admissible f x) : Valid f (score w q k D x) :=
  let ha := c.funded hx
  let ready := (c.good.printed ha).ready
  { e := validE c.good.won hx.e (rawE_valid ready)
    g := validD c.good.prepped.ok.pilot (rawD_valid ready)
    ward := c.decoder.score hx.ward hx.price.snd.snd ha (matched ..) }

lemma arc {x} (hx : Path f x) : Arc (fun t => score w q k D (x t)) := by
  have walk := c.good.walk (c.path hx)
  have sub : delta ⊆ disc 0 (0 : K) := fun t h => by rw [mem_disc, sub_zero]; exact h
  have hy : Arc x := (hx.hol 0).arc .id sub
  refine .pair (arcE hy.fst ?_) (.pair (arcD ?_)
    (c.decoder.arc hx.ward (c.path hx) (fun _ => matched ..)))
  · have g := (walk.knots 0).arc .id sub
    exact arc_pi_iff.mpr fun i => arc_pi_iff.mpr fun n =>
      ((g.apply (f.half i)).apply (f.carrier i)).apply (nat f n)
  · have g := (walk.tails 0).arc .id sub
    exact arc_pi_iff.mpr fun i => arc_pi_iff.mpr fun z => ((g.apply i).apply z).re

variable [Stress.Badge]

lemma economy {x} (hx : Admissible f x) :
    Economy b.z.year b.blank.txn (b.lamP : KC) q (w.sheet (rail k D x)) (rail k D x) := by
  have ha := c.funded hx
  have printed := c.good.printed ha
  have found := printed.ready.findings
  have tune := c.calibrated ha (rig_fixed _ _) (c.flat hx)
  obtain ⟨_, focus, -⟩ := lit c.fires (c.flat hx) ha
  exact {
    ready := by rw [← c.depth]; exact printed.ready
    cal := c.good.calendar
    paid := by rw [← c.depth]; exact printed.paid
    origin := by rw [← c.depth]; exact fun hd hc ht hn => (found.origin hd hc ht hn).2
    sharp_knot := by rw [← c.depth]; exact fun hd hc => (found.secure focus hd hc).knot
    dual := by rw [← c.depth]; exact printed.conj
    tuned := by rw [← c.depth]; exact tune }

lemma collect {x} (hx : Admissible f x)
    (high : Price (100*b.u) (score w q k D x)) :
    Price (42*b.u) (fun j z => (w.tails (rail k D x) j z).re) ∧
    Price (42*b.u) (w.knots (rail k D x)) := by
  have eco := c.economy hx
  have le : 42*b.u ≤ 100*b.u := by
    have h : 0 < b.z.year.f := by xpay b.z.year.pos []
    unfold Pict.House.u Year.p
    gcongr
    norm_num
  change Price _ (rawD _ _) ∧ Price _ (Sheet.knots _ _)
  unfold score at high
  rw [c.depth] at high ⊢
  exact ⟨(eco.clearD high.snd.fst).mono le, (eco.clearE high.fst).mono le⟩

variable [ArcTheory] [FourierTheory] [ED.Theory]

lemma corrector : Corrector (score w q k D) (gain f.c) where
  valid := c.valid
  arc := c.arc
  gain_pos := by xpay f.c.y.pos []
  error {x} hx := by
    have ha := c.funded hx
    have eco := c.economy hx
    obtain ⟨_, focus, light⟩ := lit c.fires (c.flat hx) ha
    obtain ⟨pd, pe⟩ := return_rates c.kit hx eco eco.ready.findings c.listen rfl focus light
    have p := c.decoder.identity hx.ward hx.price.snd.snd ha (matched ..)
    unfold score
    rw [c.depth]
    exact Price.pair pe (Price.pair pd (p.mono (by xpay f.c.y.pos [])))

end Setting

variable [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory] [FourierTheory]
variable [Stress.Badge] [Polar.Theory] [ED.Theory] [Ward.Theory]

/-- Closure at a tuned layout. -/
lemma solve (good : w.Valid u q) (cal : Calibrated w) (listen : q.Audible) :
    ∃ a, a.Funded ∧ w.Earn a (42*b.u) := by
  obtain ⟨D, decoder, earn⟩ := Ward.Theory.decoder good
  obtain ⟨k, kit, fires⟩ := Polar.Theory.kit good.prepped.usable good.prepped.ok.pilot
  have setup : Setting u w q k D := ⟨good, cal, listen, kit, fires, decoder⟩
  obtain ⟨x, hx, high⟩ := setup.corrector.solve (100*b.u)
  obtain ⟨pd, pe⟩ := setup.collect hx high
  have ha := setup.funded hx
  exact ⟨_, ha, earn hx.ward hx.price.snd.snd ha (matched ..) high.snd.snd pd pe⟩

public theorem finisher [J.Ray.Rule] [Layout.Track] [Glider.Track] : Finisher where
  solve _ lic prep := by
    obtain ⟨f, q, done, good, cal⟩ := calibrated lic prep
    obtain ⟨a, ha, high⟩ := solve good cal done.audible
    exact ⟨f, q, a, done.gem, done.won, good.compat, done.ok, good, ha, high⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Solve.finisher

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Solve
