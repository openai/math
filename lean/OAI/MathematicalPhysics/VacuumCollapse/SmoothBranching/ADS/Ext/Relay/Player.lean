module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCoatAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastProduce
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wardwork
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DClipBreezeAction

/-!
# License assembly

Contracts `Ember` and `Producer`. See `Produce`.

This file is part of concretizing ADS breact (in particular
tiled pencils and the clearance for demodulation), using the
layer geometry (rgeo). See the descriptions in
`Stagecast.Spark.Criteria`, `Wardrobe.API`.
Specifically, *packaging* all the pose tests of the individual
layers and layer pairs, in what becomes an actual license for
a year or pair of years. We don't have to know with which
specific arguments or in which weather the tests are met.

* Ember: after the unary checks, compare budgets and verify metric
  width even in moving frames (`paid`), so that the take genuinely
  has the qualities from Wardrobe (`dressed`). Also carry the pairing
  criterion to the family of frames: snapshot by snapshot angular
  transfer (`Turning`) suffices for the separation and angle tests;
  the label-only roll is exempt from frame motion costs.
* Producer: also with the tests on an order actually called.
  A `PlayerID` identifies a cell of the portfolio with a dressed
  member of a layer. For two such cells under `Versus`, use the
  paired pose test. Its chosen bond must work for all poses in
  question at once. This gives `against`, thus both within-year
  and across-year pair tests. Together with conditioning and
  single tests this validates the portfolio, except for short
  chords: for later crossing have `CoatCheck` give both directions
  of the additional pen criteria, throughout a common annular
  zone. See `Binder.Passport.Crossing` for these interactions.
  Independently of weather, we verify consistency with the
  real construction from Wardrobe, and lighter-crop compatibility
  on the required region (as for comparisons via Film).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Player

set_option autoImplicit false

public section

noncomputable section

section
open Ultra ZoomCalc Stage Silo DSL Stave Rotate Silo.Passport Spark
open scoped Matrix

/-! ## Ember. Pairing in different frames -/

section
variable [Zoom] {f g : Half K} {i : Iso} {a b : Coord K} {s t e : Bool} {p q : ℝ}

theorem contact :
    (f.breeze i).win.pos a = (g.breeze i).win.pos b ↔ f.win.pos a = g.win.pos b :=
  (Wardwork.pos_inj i.symm).eq_iff

theorem highMark {f : Bool → Half K} :
    HighMark s (fun e => (f e).breeze i) ((g.breeze i).win.pos b) ↔
      HighMark s f (g.win.pos b) :=
  exists_congr fun _ => exists_congr fun _ => and_congr contact Iff.rfl

theorem holds {f : Bool → Half K} (h : Holds s f g) :
    Holds s (fun e => (f e).breeze i) (g.breeze i) :=
  fun _ _ r a b c => highMark.mpr (h r a b (highMark.mp c))

theorem rolled {r} (h : Rolled p s t e f g r) : Rolled p s t e (f.breeze i) (g.breeze i) r where
  phase x y z := h.phase x y (contact.mp z)
  agree x y z y' z' := h.agree x y (contact.mp z) y' (contact.mp z')

/-- Angular formulas where we need them. -/
structure Turning (f : Half K) (i : Iso) (s : Bool) : Prop where
  light {a : Coord K} : Bright (f.light a) → f.Breezy i a
  mark {a : Coord K} : Bright (f.mark s a) → f.Breezy i a

section
variable (u : Turning f i s) (v : Turning g i t)
include u v

theorem strong (h : Strong p s f g) : Strong p s (f.breeze i) (g.breeze i) where
  ring x y z := by
    rw [(u.light x).ring (v.light y)]
    exact h.ring x y (contact.mp z)
  chime x y z := by
    rw [(u.mark x).chime (v.light y)]
    exact h.chime x y (contact.mp z)

theorem weak (h : Weak p q f g) : Weak p q (f.breeze i) (g.breeze i) where
  sep x y z := by
    rw [(u.light x).sep]
    exact h.sep x y (contact.mp z)
  dir x y z := by
    rw [(u.light x).dir, (v.light y).dir, ← Matrix.mulVec_sub]
    exact Wardwork.price_rotate i.symm (h.dir x y (contact.mp z))

end

theorem turning {c : Costume K} {band} (h : c.Dressed band) (e : Bool) (v : Sky) :
    Turning (c.half e (v 2)) (wind v) c.short := by
  have g := (h.entry.escort e).trim v
  have thru {a} (ha : (c.sky.half e v).haze c.short a = 1) :
      (c.half e (v 2)).Breezy (wind v) a :=
    h.breezy (.milli (le_trans (by norm_num) (g.ink (ha.symm ▸ bright_one))))
  exact ⟨fun x => thru (g.of_light x.pos), fun x => thru (g.of_mark x.pos)⟩

theorem paired {c d : Costume K} {k l} {i : Bool} {B} (g : c.Dressed k) (h : d.Dressed l)
    (w : c.gear.b = d.gear.b) (r : Pledge c d i B) :
    Paired c.sky d.sky i (B.pull (fun v => v 2)) where
  widths := w
  strong j e v := strong (turning g e v) (turning h i v) (r.strong j e _)
  weak j e v := weak (turning g e v) (turning h i v) (r.weak j e _)
  tiled := r.tiled
  roll j := Wardwork.down_uniform (r.roll j)
  rolled j e _ := rolled (r.rolled j e _)
  holds j _ := holds (r.holds j _)

end

variable [Request] [Design] [Forecast] [Block]

/-! ## Ember. Paying -/

section
variable [Zoom] [Desk] [Calendar]

/-- Basic expenses. -/
structure Funds (w : ℝ) (y : Slip) (t : Toll) : Prop where
  η : 0 ≤ t.η
  fee : 0 ≤ t.fee
  margin : t.η ≤ t.charge
  cap_fee : t.fee ≤ t.cap
  cap : t.cap ≤ t.charge
  width : w ≤ t.charge / 10^75
  wide : t.wide ≤ t.charge
  pitch (a) : 10^6 * t.charge < y.year.pen a 20000
  stitch (a) : 10^6 * y.year.pen a 20000 < y.year.pen a 45000

omit [Block] [Desk] [Calendar] in
theorem Funds.wide₀ {w y t} (h : Funds w y t) : 0 ≤ t.wide :=
  mul_nonneg h.fee (by positivity)

theorem financed {w y k r t} (a : Capital y) (m : Means y w k r t) (hw : 0 ≤ w) :
    Funds w y t := by
  have n : 0 ≤ Calendar.dw * (s 650 : ℝ) :=
    mul_nonneg Calendar.dw_nonneg (by positivity)
  have e : 0 ≤ t.η := (mul_nonneg (by positivity) n).trans m.η.le
  have f : 0 ≤ t.fee := by
    rcases m.fee with h|⟨_,h⟩
    · exact h.symm ▸ e
    · exact h.ge
  have hcap := f.trans m.cap_fee
  have ym := m.η_bound
  have sixty : (1 : ℝ) ≤ (Design.c 60 : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (c_pos (by decide))
  have rise := le_mul_of_one_le_right (e.trans ym) sixty
  have delta : t.η ≤ y.dialPrices.Δ := by linarith only [e, ym, rise, a.Δ]
  have fund : 10^100 * (w + t.η) < t.charge := by
    linarith only [n, a.tailored.finer_pos, m.charge, delta]
  have lower : t.η ≤ t.charge := by linarith only [hw, e, fund]
  have lo := e.trans lower
  have first (x) : 10^6 * t.charge < y.year.pen x 20000 := by
    linarith only [lo, m.upper, a.pitch x]
  refine ⟨e, f, lower, m.cap_fee, ?_, ?_, m.wide, first, fun x => ?_⟩
  · linarith only [hcap, m.cap_charge]
  · linarith only [hw, e, fund]
  · linarith only [lo, first x, a.stitch x]

omit [Block] [Desk] [Calendar] in
theorem Funds.valid [PiecerAll] {w} {a : Take} {t} (h : Funds w a.b.slip t) (g : a.Solo t) :
    (a.gear t).Valid := by
  have b := ((g.fit.broad false).groom 0).fit
  have f := h.cap_fee.trans h.cap
  refine ⟨h.η, h.fee, h.fee, h.fee.trans h.cap_fee, h.margin, f, f, h.cap,
    h.pitch _, h.stitch _, b.port_pos, b.port_small.trans (by norm_num), b.port_low.mono ?_⟩
  apply (min_le_right _ _).trans
  change t.fee / 100 ≤ t.fee
  linarith only [h.fee]

end

variable [Aperture] [Vista] [Bell] [Rider] [PiecerAll]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill} {a : Take} {t : Toll}

theorem funds [Cash] (hp : p.OK) (hs : s.OK p) (ha : a.Pays s t) : Funds s.w a.b.slip t := by
  have h := Cash.audit hp hs
  have f := ha.fees
  rw [ha.eq] at f ⊢
  exact financed h.capital (h.means f) hs.nonneg

theorem solo [Unary] (hp : p.OK) (hs : s.OK p) (ha : a.Pays s t) : a.Solo t :=
  (Unary.score _).live hp hs rfl ha

end

section
variable [Cash] [Unary] [Warden.LowTheory] [Warden.DriftTheory] [ElemTheory]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook] [Geod.RoundTheory]
variable [Margin] [Province.Trust]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill} {a : Take} {t : Toll}

theorem paid (hp : p.OK) (hs : s.OK p) (ha : a.Pays s t) : (a.costume t).Paid := by
  obtain ⟨_,b⟩ := hp.depot.budget
  obtain ⟨_,u⟩ := hp.depot.view
  have m : (a.costume t).nom = s.b.nom := congrArg Brochure.nom ha.eq
  have h := funds hp hs ha
  have fee : s.w ≤ bid (a.costume t).gear := h.width
  have far (v x) (hx : 6 ≤ Hall.radius x) : s.b.nom v x = keta 4 :=
    (hs.taut.fake v x hx).trans (u.firm.mink x (le_trans (by norm_num) hx))
  refine ⟨h.valid (solo hp hs ha), ?_, ?_, ?_⟩ <;> rw [m]
  · intro v x
    have c : Bright (1e-7 : K) := ⟨1/10^7, by norm_num, by
      rw [map_div₀, map_one, map_pow, map_ofNat]; norm_num⟩
    exact (hs.taut.wholesome b.err_tiny v x (b.wholesome x)).healthy c.pos c.low
  · exact hs.taut.width.mono' fee
  · exact (Breeze.base_width hs.taut.width far hs.nonneg).mono' fee

theorem dressed [Wardrobe] (hp : p.OK) (hs : s.OK p) (ha : a.Pays s t) :
    (a.costume t).Dressed a.band :=
  (solo hp hs ha).fit.dressed (paid hp hs ha)

end

theorem ember [Wardrobe] : Ember where
  paid := paid
  dressed := dressed
  paired hp hs hs' ha hb := paired (dressed hp hs ha) (dressed hp hs' hb) rfl

end

/-! ## Producer. Non-weather checks -/

variable [Press] [Head] [Harmony]

section
variable [Cash] [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill}
variable (hp : p.OK) (hs : s.OK p)
include hp hs

theorem base {k x} (hx : x ∈ Press.cells k) :
    ∃ a : Take, a.At s (Toll.base s.b.slip.year) ∧ x = a.cell ∧ k = a.crop := by
  obtain ⟨a,m,e,r,_,rfl⟩ := take_exists s.b k false hx
  exact ⟨a,⟨m,e,by rw [e]; exact (Cash.audit hp hs).base ..⟩,rfl,r.symm⟩

theorem render [Unary] [Ember] (v) (l : Hy (Ledger ℝ)) (hl : (s.b.ledger v).Link l)
    (k x) (hx : x ∈ Press.cells k) :
    (Press.staveK s.b.print (s.b.ledger v) k x).Renders (Press.staveRaw s.b.print l k x) ∧
    Models (Press.bandK s.b.print (s.b.ledger v) k x) (Press.bandRaw s.b.print l k x) := by
  obtain ⟨a,h,rfl,rfl⟩ := base hp hs hx
  have u := solo hp hs h.pays
  have d := Ember.dressed hp hs h.pays
  rw [← h.eq] at hl ⊢
  rw [a.press_stave,a.press_band]
  simp only [Take.cell, Harmony.staveRaw, Harmony.bandRaw]
  exact ⟨d.render (u.half hl), u.band hl⟩

theorem lighter [Era] [Film] (v x) (hx : x ∈ Press.cells .lite) :
    ∃ U, (∀ z, 1e-7 * s.b.slip.dial.W ≤ s.b.hall.level z → z ∈ U) ∧
      Facing (s.b.slip.year.pen x 20000) (s.b.slip.leaflet.ratio x)
        U .ident false false
        (Press.staveK s.b.print (s.b.ledger v) .full x)
        (Press.staveK s.b.print (s.b.ledger v) .lite x)
        (Press.bandK s.b.print (s.b.ledger v) .full x)
        (Press.bandK s.b.print (s.b.ledger v) .lite x) := by
  rw [Harmony.cells, ← Harmony.cells .full] at hx
  obtain ⟨a,h,rfl,k⟩ := base hp hs hx
  let b := {a with crop := .lite}
  rw [k, ← h.eq, a.press_stave, a.press_band]
  change ∃ U, _ ∧ Facing a.pitch a.ratio U _ _ _ _
    (Press.staveK b.b.print (b.b.ledger v) b.crop b.cell) _
    (Press.bandK b.b.print (b.b.ledger v) b.crop b.cell)
  rw [b.press_stave, b.press_band]
  rcases (Era.years _ hp hs rfl h).surveyed k.symm v with ⟨f,g⟩ | ⟨U,m,t⟩
  · have e : a.stave v = b.stave v :=
      congrArg (Half.stave a.role.tiled) (funext f)
    rw [e, g]
    exact ⟨_, fun _ _ => Set.mem_univ _, .refl ..⟩
  · have u := h.valid hs
    exact ⟨U, m, Film.facing hp u ⟨u.plays,u.event⟩ t⟩

end

/-! ## Producer. Casting -/

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar] [D.Geo.Widget] [T.Disk.Engine]

/-- Identify an actual outer cell with a paid and dressed take. -/
structure PlayerID (o : Order) (d : Bool) (a : Take) : Prop extends o.Called d a where
  solo : a.Solo o.toll
  dressed : (a.costume o.toll).Dressed a.band
  funds : Funds (o.e.day d).w a.b.slip o.toll
  raw : (o.e.day d).b.stave (o.lot d).survey a.cell = a.stave
  gear : (o.folio d).gear o.toll a.cell = (a.booth o.toll).gear
  base : (o.folio d).base = (a.booth o.toll).nom
  stave : (o.folio d).stave a.cell = (a.booth o.toll).stave
  band : (o.folio d).band a.cell = Passport.band a.band
  mast : (o.folio d).mast a.cell = (a.booth o.toll).mast

variable {p : Province} {o : Order} {d d' : Bool} {a b : Take} {P : Tabs.Weather (Fin 3)}

section
variable [Cash] [Ember] [Unary] (hp : p.OK) (ho : o.OK p)
include hp ho

theorem identify (h : o.Called d a) : PlayerID o d a := by
  have t := ho.1.day d
  have lane : a.b.hall.lane = .main := by
    rw [h.eq, t.edition.hall]
    exact hp.main
  have z : sector a.b.hall.lane a.cell = .relay :=
    sector_relay.mpr ⟨(mem_outer.mp h.outer).2, lane⟩
  have raw : (o.e.day d).b.stave (o.lot d).survey a.cell = a.stave := by
    rw [← h.eq]
    funext v
    simp only [Brochure.stave, Ticket.stave, z, ← h.crop, a.press_stave]
  have g := Ember.dressed hp t h.toAt.pays
  have sky : (o.folio d).stave a.cell = (a.booth o.toll).stave :=
    (congrArg Passport.stave raw).trans g.stave.symm
  refine ⟨h, solo hp t h.toAt.pays, g, funds hp t h.toAt.pays, raw,
    ?_, ?_, sky, ?_, ?_⟩
  · unfold Portfolio.gear
    rw [sky]
    unfold Order.folio
    rw [← h.eq]
    rfl
  · exact congrArg (fun b : Brochure => Passport.base b.nom) h.eq.symm
  · have band : (o.e.day d).b.band (o.lot d).survey a.cell = a.band := by
      rw [← h.eq]
      funext v
      simp only [Brochure.band, Ticket.band, z, ← h.crop, a.press_band]
    exact congrArg Passport.band band
  · have mast : masts (o.e.day d).b (o.lot d).survey (o.lot d).short a.cell = a.mast := by
      rw [← h.eq]
      funext v
      simp only [masts, mastOf, z, ← h.crop, ← h.short, a.head_mast]
    exact (congrArg Passport.mast mast).trans g.mast.symm

theorem actor {x} (hx : x ∈ (o.lot d).outer) :
    ∃ a : Take, x = a.cell ∧ PlayerID o d a := by
  have g := ho.2.paid d
  obtain ⟨a,m,e,r,s,rfl⟩ := take_exists (o.e.day d).b _ (o.lot d).short (g.cells hx)
  refine ⟨a,rfl,identify hp ho ⟨⟨m,e,?_⟩,hx,r,s⟩⟩
  rw [e,r]
  exact g.roomy _ hx

end

/-! ## Producer. The tests -/

namespace PlayerID
omit [Harmony]

omit [Aperture] [Vista] [Rider] in
theorem equipped (h : PlayerID o d a) (lit : o.Lit P) :
    Equipped o.toll ((o.folio d).gear o.toll a.cell) (o.folio d).base
      ((o.folio d).stave a.cell) ((o.folio d).band a.cell) ((o.folio d).mast a.cell) := by
  have t (e) : Token o.toll (ruling (a.booth o.toll).stave e) := by
    by_cases fly : a.role = .fly
    · exact lit.token h.toCalled fly e
    · exact h.dressed.token (h.solo.sharp fly) rfl rfl e
  rw [h.gear, h.base, h.stave, h.band, h.mast]
  exact ⟨h.dressed.entry.stave, h.dressed.entry.mast, h.dressed.band, t⟩

variable [Spark.Theory]

omit [Aperture] [Vista] [Rider] in
theorem single (h : PlayerID o d a) (lit : o.Lit P) :
    Tabs.Solo P ((o.folio d).gear o.toll a.cell) o.toll.wide (o.folio d).base
      ((o.folio d).stave a.cell) ((o.folio d).mast a.cell) := by
  rw [h.gear, h.base, h.stave, h.mast]
  exact h.dressed.entry.solo h.funds.wide₀ h.funds.wide (lit.single h.toCalled)

theorem against [Ember] (h : PlayerID o d a) (k : PlayerID o d' b)
    (hp : p.OK) (ho : o.OK p) (lit : o.Lit P) (v : Versus o.e d a d' b) (i) :
    Against P o.toll ((o.folio d).gear o.toll a.cell) (o.folio d).base
      ((o.folio d).stave a.cell) ((o.folio d).mast a.cell)
      ((o.folio d').ruling b.cell i) := by
  obtain ⟨_,r,g⟩ := lit.double h.toCalled k.toCalled v i
  have pair := Ember.paired hp (ho.1.day d) (ho.1.day d') h.toAt.pays k.toAt.pays r
  rw [h.gear, h.base, h.stave, h.mast, Portfolio.ruling, k.stave]
  exact pair.cross h.dressed.entry k.dressed.entry h.funds.wide₀ h.funds.wide g

end PlayerID

variable [Cash] [Unary] [Ember] [Spark.Theory] (hp : p.OK) (ho : o.OK p) (lit : o.Lit P)
include hp ho lit

theorem valid : (o.folio d).Valid P o.toll (o.lot d).outer where
  leaflet _ := (Cash.audit hp (ho.1.day d)).capital.leaflet
  each hx := by
    obtain ⟨_,rfl,h⟩ := actor hp ho hx
    exact h.equipped lit
  solo hx := by
    obtain ⟨_,rfl,h⟩ := actor hp ho hx
    exact h.single lit
  pair hx hy yx := by
    obtain ⟨_,rfl,h⟩ := actor hp ho hx
    obtain ⟨_,rfl,k⟩ := actor hp ho hy
    exact h.against k hp ho lit
      (.inl ⟨rfl, yx, h.crop.trans k.crop.symm, h.short.trans k.short.symm⟩)

theorem after (pair : o.e.pair) :
    (o.folio false).After P o.toll o.y.outer (o.folio true) o.z.outer := by
  intro y hy i x hx
  obtain ⟨_,rfl,h⟩ := actor (d := false) hp ho hx
  obtain ⟨_,rfl,k⟩ := actor (d := true) hp ho hy
  refine h.against k hp ho lit (.inr ⟨pair,rfl,rfl,?_⟩) i
  rw [h.short, h.crop, k.crop]
  exact ho.2.pair pair

variable [CoatCheck]

omit [Spark.Theory] in
theorem cuff {x} (hx : x ∈ (o.lot d).outer) :
    D.Geo.Pair.Cuff P o.toll.wide o.toll.η ((o.folio d).gear o.toll x)
      p.hall.ann.gCart (occ o.zone) ((o.folio d).stave x) ((o.folio d).mast x) := by
  obtain ⟨_,rfl,h⟩ := actor hp ho hx
  rw [h.gear, h.stave, h.mast]
  exact CoatCheck.cuff hp ho h.toAt h.solo h.dressed (lit.lining h.toCalled)

theorem give : o.Given p P where
  outer d := ⟨valid hp ho lit, fun hx => (cuff (d := d) hp ho lit hx).lapel⟩
  allow d _ hx := (cuff (d := d) hp ho lit hx).hem
  after := after hp ho lit

end

theorem producer [Cash] [Unary] [Ember] [Film] [Era] [CoatCheck] [Spark.Theory] :
    Producer where
  cast hp ho hx := by
    obtain ⟨_,rfl,h⟩ := actor hp ho hx
    exact ⟨_, h.toCalled, rfl, h.raw⟩
  give hp ho lit := give hp ho lit
  treaty g := {
    give := fun hp ho h => give hp ho (g hp ho h)
    cells := fun k => (Harmony.cells k).trans (Harmony.cells .full).symm
    render := fun hp hs => render hp hs
    lite := fun hp hs => lighter hp hs }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Player.ember
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Player.producer

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Player
