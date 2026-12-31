module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Exit.Inflation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnFuseBank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnArcherAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.LabTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnClasp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.VoucherCalder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GraftVentLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.UriIncentive

/-!
# Operating the exit gate

ADS `dann`, F.D9–11, exit. Completion of the inflation argument
(`Band.Exit.Theory`):

* for this step we have the clasp (`Latch`), including cut along
  calendar channels; use that and the aperture mask to actually
  build stock from our record and forecaster;
* for the gate checkpoint, speakers are getting paid and even
  transport in the local rail plays well here;
* with lab control, we now can pass through restoration, so both
  families form reels; they provide the test for the axial toll
  calculation. See `Control.pass`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Exit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Engine Engine.Kiln Place

variable [Request] [Design] [Forecast] [E.Size] [Socket] [Zoom]

open Classical

variable {b : Book}

/-! ## Mask -/

section
omit [E.Size] [Socket]

theorem masked [Geo.PostTheory] [ElemTheory]
    {a : Atlas b} (h : Shelter a) (k : Frames b) :
    ∃ f, Trim f b := by
  obtain ⟨f, hf, hl, hs⟩ :=
    h.exists_lid (show (605 : ℝ) < 608 by norm_num) k (bar_lane b) (end_outer b)
  simp only [block, map_ofNat] at hl hs
  exact ⟨f, hf, hs _, hl _⟩

/-! ## Pieces -/

/-- Channels of a piece: last stars of that part (thus fresh). -/
def lot (b : Book) (i : Part) : Kin b.page :=
  {c | ∃ r : Ray b.page, c = .ray r ∧ Last b r.node.job ∧ r.part = i}

private theorem lot_fresh (i : Part) : lot b i ⊆ Kin.fresh (J b) := by
  rintro _ ⟨r, rfl, last, -⟩
  exact ⟨r, rfl, last.date.ge⟩

private theorem ret_cases {e : Code b.page K} (mem : channel e ∈ Kin.ret) :
    e = 0 ∨ (e ≠ 0 ∧ e.Single) := by
  rw [channel] at mem
  split_ifs at mem
  · exact .inl ‹_›
  · exact .inr ⟨‹_›, ‹_›⟩
  · rcases mem with h | ⟨_, h⟩
    · cases h
    cases h

private theorem mem_lot (i : Part) {l : Label b.page} (m : channel l.1 ∈ Kin.ret) :
    channel l.1 ∈ lot b i ↔ Owns b i l := by
  rcases ret_cases m with z | ⟨ne, s⟩
  · simp [channel, z, Owns, lot]
  · simp [channel, lot, Owns, ne, s]
    constructor
    · rintro ⟨_, h, g⟩; cases h; exact g
    · exact fun h => ⟨_, rfl, h⟩

end

variable {o : Office b} {Y : Page b} {u : Packet b.page}

omit [Socket] in
private theorem coin_ret (F : Fair o) {e : Code b.page K} (m : channel e ∈ Kin.ret) (X) :
    coin o X e = o.vignette.coin X e := by
  rcases ret_cases m with z | ⟨ne, s⟩
  · simp [coin, channel, z, F.coinage.zero]
  · simp [coin, channel, ne, s]

/-- Manufacture the stock of `Inflation` from the forecaster:
grab the violating waveform (`off`); also the pieces
not violating but excepted from some gate's wage rule. -/
def depot (o : Office b) (f : KV 4 → K) (u : Packet b.page) : Stock b where
  base := u
  remainder := off o u
  pieces i := keep (lot b i) (tone o 0 u)
  mask := f

variable (x : Input o Y u) (L : Latch o (wage b))
include x L

omit L in
private theorem quiet_eq (f) : (depot o f u).quiet = tone o 0 u := by
  change u - (_ - _) = _
  rw [x.ret, sub_sub_cancel]

private theorem retained {d l} (i : CartInt l) (n : (tone o 0 u).seats d l ≠ 0) :
    channel l.1 ∈ Kin.ret :=
  (L.keep_eq ((L.tone_law .zero).closed x.cabin) .ret).mp (L.keep_ret_tone x.cabin .zero) d l i n

theorem parts (F : Fair o) (f) : (depot o f u).Parts o where
  has := by rw [quiet_eq x]; exact ((L.tone_law .zero).closed x.cabin).has
  single i := by
    rw [quiet_eq x]
    exact fun n ne => ((ret_cases (retained x L i n)).resolve_left ne).2
  echo {d l} i c := by
    rw [quiet_eq x]
    by_cases m : channel l.1 ∈ Kin.ret
    · have e := L.pure_tone x.cabin .zero i m d c
      rw [zero_mul, add_zero, coin_ret F m] at e
      exact e
    · have z (d) : seatL d l (tone o 0 u) = 0 :=
        not_ne_iff.mp (mt (retained x L i) m)
      rw [z, z, smul_zero]
  cut j {d l} i := by
    rw [quiet_eq x]
    apply (L.out_keep ((L.tone_law .zero).closed x.cabin) (lot b j) d i).trans
    change _ = if Owns b j l then (tone o 0 u).seats d l else 0
    by_cases z : (tone o 0 u).seats d l = 0
    · simp [z]
    · simp only [mem_lot j (retained x L i z)]

private theorem fee (hs : handle o ≤ opening b) (j : Part) {X} (hx : X ∈ bar b) :
    Here X (partPay b) (keep (lot b j) (tone o 0 u)) := by
  -- insert `keep fresh` and commute to get paid
  have keep_lot := L.keep_law (lot b j)
  have tone0 := L.tone_law .zero
  have fresh := L.keep_law (.fresh (J b))
  have c := fresh.closed x.cabin
  have p : Here X (freshPay b) (keep (.fresh (J b)) u) := x.fresh hx
  have p' := keep_lot.here (tone0.closed c) (tone0.here c p)
  rw [L.tone_keep x.cabin _ .zero, L.keep_inter (tone0.closed x.cabin),
    Set.inter_eq_left.mpr (lot_fresh j)] at p'
  exact fun a w => (p' a w).mono (by linarith only [hs, partPay_le b])

theorem ready [IntegrationTheory] [GenericAPI.BoundTheory] [BoilerTheory]
    (hs : handle o ≤ opening b)
    (ky : Legal o (wage b) (shadow o Y)) (h : Fixture o)
    {f} (t : Trim f b) (k : Lid.Fits f o (wage b)) :
    (depot o f u).Ready o Y where
  toTrim := t
  fits := k
  shadow := ky
  base := x.met
  cost := x.price
  remainder := L.off_law.met x.cabin x.met
  pieces j := let g := L.tone_law .zero; (L.keep_law _).met (g.closed x.cabin) (g.met x.cabin x.met)
  high := t.bar_bound fun _ hx => x.off hx
  grows j := t.bar_bound fun _ hx => fee x L hs j hx
  close := by
    apply ((h.well x.met x.price).sub h.full (.of_legal ky)).fit_of_total h.full.stable t
    rw [total_sub]
    exact fun _ hx => x.fit hx

omit x L

/-! ## Wage assignment

To impose gate consistency costs a few explicit linear equations:
through any two rays; at a whole last star, minus one part.
These are covered by the bank's general wage algebra.
-/

open Engine.Aurora
section
omit [E.Size] [Socket]

private theorem star_bijection {job : Job b.page} (last : Last b job) :
    ∃ h : Ask b.page, h.node.job = job ∧ h.node.kind ≠ .cut ∧
      ∀ r : Ray b.page, r.node.job = job → h.hit r.part = r := by
  have root {n : Node b.page} (eq : n.job = job) : n = .root job := by
    subst job; exact last.root
  cases job with
  | cut => cases last.1
  | loom => cases last.1
  | star d v =>
    refine ⟨⟨.root (.star d v), ()⟩, rfl, (fun he => by cases he), ?_⟩
    rintro ⟨n, l⟩ e
    cases root (n := n) e
    rfl

theorem registry [Wire] {j : Jar b} (bank : Fuse.Banked j.a) : Registry j where
  pair c job works r t er et := by
    have w : ∀ u ∈ ({r, t} : Set _), j.a.works c u.node.job := by
      rintro _ (rfl | rfl)
      · rwa [er]
      · rwa [et]
    obtain ⟨L, h⟩ := Fuse.assign_small (j := 0) bank w (.inl ⟨r, t, subset_rfl⟩)
      (fresh := {r, t}) (by simp)
      (Finset.card_le_two.trans_lt (lt_of_lt_of_le (by decide) dims.big))
    refine ⟨L, ?_⟩
    rintro k rfl hrt hv
    exact h k.r hrt k.x hv
  star c job works last i := by
    obtain ⟨h, rfl, nc, hit⟩ := star_bijection last
    obtain ⟨L, r⟩ := Fuse.receipt bank h nc works i
    refine ⟨L, ?_⟩
    rintro k rfl eq ne vis
    have p := r.hit k.r.part ne
    rw [hit k.r eq] at p
    exact p k.x vis

end

/-! ## Corridor gate -/

namespace Open
omit [E.Size] [Socket]

private theorem closed : Closed b .second (lane b) :=
  (Closed.fuzzy_low (.of_le (res_lane b).lt.le)).inter
    ((Closed.fuzzy_high (.of_le (bound_end b).lt.le)).inter
      (Closed.admit (t := 608) (by norm_num) (by norm_num)))

variable {j : Jar b} {s : Show j} (h : Open s)
include h

theorem tile (i : Part) : (kiosk s i).Tile s .second where
  toValid := kiosk_valid s i
  axis := Iff.rfl
  halo := lane_halo
  closed := closed
  plate := lane_plate h.shelter
  still _ g := False.elim g
  band _ _ _ _ _ := ⟨Iff.rfl, fun _ _ _ => by simp [kiosk]⟩
  fixed := by
    refine ⟨101 * b.d, fun x y e a θ k => ⟨Iff.rfl, fun _ _ _ => ?_⟩⟩
    have p : High (100 * b.d) ((a, θ, y) - (a, θ, x)) := by
      simp only [Prod.mk_sub_mk, sub_self]
      exact .pair .zero (.pair .zero (e.high (by linarith only [d_pos b])))
    simp only [kiosk, h.same i p]

theorem rail (i : Part) :
    (kiosk s i).Rail s .wall {y | Fuzzy (b.ann.level y) (exitDo b)} where
  ride r u _ _ _ _ := by
    refine ⟨trivial, fun L => ?_, False.elim⟩
    obtain ⟨w, a, -⟩ := h.shelter.shutter_set r.step
    refine ⟨?lane, h.passage i L ?lane r.speaks r.child⟩
    exact ⟨L.1.trans w, u, (a _).mp L.2.2⟩
  focus e := by cases e
  quiet e := by cases e
  global e := by cases e

end Open

omit [Socket] in
theorem screening_valid (o : Office b) : (screening o).Valid :=
  (running b).1.showing (by eprice [b.yr.pos]) _

theorem monitor [FourierTheory] [VentTheory]
    (hot : o.Hot) (guard : o.Guarded)
    (paid : Open (screening o))
    (shift : ∀ X ∈ lane b, ∀ a c,
      o.oracle.venue (a + Pi.single 1 c) X = o.oracle.venue a X) (i) :
    Monitor o i := by
  have d := guard.corner (screening_valid o) Season.warm_valid (paid.tile i)
  have v : o.rig.Place .second o.ether (booth o i) (.mac none) :=
    d.place (by simp) .mac_none
  have lit := hot.sound.lit v
  refine ⟨lit.bare, lit, ?_, venue_marked shift i, fun hc a t z L =>
    guard.ether hc a t z (lane_halo L)⟩
  intro u hu m n
  change booth o i (fun z => Clock.mean (u z.1) z.2.2 m n)
  simp only [Clock.mean_apply_apply]
  exact v.mean (hu m n)

/-! ## Counting response -/

open Pump

section
omit [E.Size] [Socket]

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- A sky-dependent output `f`, tested through a parameter-polydisc
family `g`. Deleting any part achieves invariance. -/
structure Test (b : Book) (f : Air → A) (g : Air → Params → A) : Prop where
  hol (a) : Hol (g a) (domain Part)
  deleted {i t} : t ∈ domain Part → t i = 0 →
    ∀ a c, g (a + Pi.single 1 c) t = g a t
  actual (a) : Price (target b) (g a (test b) - f a)

namespace Test
variable {f f' : Air → A} {g g' : Air → Params → A}

theorem sub (h : Test b f g) (h' : Test b f' g') :
    Test b (fun a => f a - f' a) (fun a t => g a t - g' a t) where
  hol a := (h.hol a).sub (h'.hol a)
  deleted ht del a c := by rw [h.deleted ht del, h'.deleted ht del]
  actual a := by rw [sub_sub_sub_comm]; exact (h.actual a).sub (h'.actual a)

theorem toggle (h : Test b f g) (p : ∀ a, Price (target b) (f' a - f a)) :
    Test b f' g :=
  { h with actual := fun a => (h.actual a).sub_trans (p a).sub_symm }

theorem toll [ArcTheory] (h : Test b f g)
    (p : ∀ t ∈ domain Part, ∀ a, Price (pay b 8) (g a t))
    (a : Air) (c : K) :
    Price (target b) (f (a + Pi.single 1 c) - f a) := by
  refine (h.actual _).sub_symm.sub_trans (Price.sub_trans ?_ (h.actual _))
  apply Price.mono _ (toll_payment b)
  apply deletion_all ((h.hol _).sub (h.hol _))
    (fun _ ht => (p _ ht _).sub (p _ ht _)) (radius_pos b)
  exact fun _ _ ht del => sub_eq_zero.mpr (h.deleted ht del a c)

end Test
end

/-! ## Final verification at the exit -/

/-- Lab and auction hypotheses for the calculation. -/
structure Control (z : Slip) (o : Office b) : Prop where
  fair : Fair o
  fixture : Fixture o
  monitor (i) : Monitor o i
  exit : (screening o).Exit
  frames : Frames b
  quiver : QuiverLaw o
  latch : Latch o (wage b)
  station : Station o z (wage b)
  security : Security o (wage b)
  forecast : Forecasting o (wage b)
  sonar : Sonar o (wage b)
  aim_ok : 9.55 * z.year.P 1 ≤ aim b
  handle_ok : handle o ≤ opening b

omit [Size] [Socket] in
theorem balcony_walk {p} (hp : balcony b p) : Walk b p :=
  ⟨hp.2.2.mono b.yr.nextScale.Δ_pos.le (by norm_num), (balcony_mark hp).cost.price⟩

namespace Control
variable {z : Slip} (h : Control z o)
include h

theorem restored {i} (hy : Legal o (wage b) Y) (v : Viewed o i Y) :
    Viewed o i (restore o Y) :=
  have g := h.fair.open_
  h.security _ (g.tile i).bare (g.tile i) rfl (g.rail i) hy v

theorem low_tariff : tariff o ≤ penny b := by
  unfold tariff
  linarith only [h.fixture.small, penny_large b, opening_pos b]

theorem reel_full {s : Stock b}
    (r : s.Ready o Y) (hy : Legal o (wage b) Y)
    (g : Reel o (shadow o Y) (s.bare o Y)) :
    Reel o Y (s.full o Y) where
  legal ht := (h.station.wall.stroke .bare .second (g.legal ht) h.station.zero).legal
  hol _ a d := h.station.wall.arc .bare .second
    (fun _ ht => g.legal (d ht)) (fun _ _ => h.station.zero) (g.hol a d) (.const 0)
  viewed ht del := h.restored (g.legal ht) (g.viewed ht del)
  actual := hy
  close := by
    have c := h.station.wall.stability .bare .second (g.legal (test_mem b)) h.station.zero
      g.actual h.station.zero r.close_bare (by rw [sub_self]; exact .zero)
    change Price _ (_ - restore o (shadow o Y)) at c
    rw [h.station.inverse hy] at c
    exact c.mono (by linarith only [fit_target b, h.low_tariff])

variable [ArcTheory] [IntegrationTheory] [FourierTheory]

theorem entry {F} (g : Reel o Y F) : Ark.Porch z o (total Y) := by
  intro d corridor ap l i c
  obtain ⟨L, small⟩ := porch_lane corridor.1 corridor.2 ap
  refine (g.porch d l c h.fixture h.fair i L ?_).mono h.aim_ok
  intro adm ne
  obtain ⟨_, _, _, ent⟩ := adm.entry ne
  exact h.exit.single ent ne small

variable [HullTheory] [AfterTheory] [Axis.Theory]
variable {p : KV 4}

omit [ArcTheory] in
theorem tester {F} (g : Reel o Y F) {l} (hl : l = .bare ∨ l = .second)
    (hp : balcony b p) :
    Test b (fun a => axis o l Y a p) (fun a t => axis o l (F t) a p) where
  hol a _ arc d := h.sonar.arc l (fun _ ht => g.legal (d ht)) (g.hol arc d) p (balcony_walk hp) a
  actual a := by
    apply (h.sonar.lip l (g.legal (test_mem b)) g.actual g.close p (balcony_walk hp) a).mono
    have s : far b ≤ opening b := by unfold far; eprice [f_pos b]
    linarith only [s, penny_large b, opening_pos b]
  deleted {i _} ht ti a c := h.quiver.congr (balcony_walk hp) fun _ hz e =>
    (h.monitor i).shift_J hl (h.station.mac.done (g.legal ht) l) (g.viewed ht ti) a c hz
      (by rw [e]; exact balcony_lane h.fair.open_.shelter hp)

/-- Two reels in parallel: from porch recovery we already have entry.
Now *subtract the tests*. The difference is expensive throughout
(via restoration, called the sonar gift); that extra credit in Schwarz
pays for even the m+1 threshold we want here. -/
theorem pass {F}
    (g : Reel o (shadow o Y) F)
    (k : Reel o Y (restore o ∘ F)) :
    Pass z o Y where
  entry := h.entry k
  toll p hp a c := by
    have w := balcony_walk hp
    have u := h.tester g (.inl rfl) hp
    have v := (h.tester k (.inr rfl) hp).toggle fun a => (h.sonar.toggle k.actual p w a).mono
      (pay_mono b (by change m + 1 ≤ m + 8; linarith))
    exact (v.sub u).toll (fun _ ht => h.sonar.gift (g.legal ht) w) a c

theorem leave [Geo.PostTheory] [ElemTheory] [GenericAPI.BoundTheory] [BoilerTheory]
    (q : Input o Y u) : Pass z o Y := by
  obtain ⟨f, trim⟩ := masked h.fair.open_.shelter h.frames
  have shadow := (h.station.shadow_stroke q.legal).legal
  have r := ready q h.latch h.handle_ok shadow h.fixture trim (trim.lid.fits h.forecast)
  have g := Stock.reel_bare r (parts q h.latch h.fair f) h.fixture h.fair h.monitor
  exact h.pass g (h.reel_full r q.legal g)

end Control

/-! ## From lab authority to control -/

/-- Paying for the forecast chamber. -/
theorem fixture {z} (l : Licence o) (s : Station o z (wage b)) :
    Fixture o where
  lit := s.mac.lit _
  small := by linarith only [s.mac.opening_ge, (levels b).1, (levels b).2.1]
  paid hu pu := by
    have v : Ret.mac none ≠ .full := by simp
    exact (l.thermal (screening_valid o) Season.warm_valid v).paid
      ⟨hu, pu.mono (by eprice [f_pos b])⟩

theorem venue_shift (k : Radial o (wage b)) (X) (h : X ∈ lane b) (a c) :
    o.oracle.venue (a + Pi.single 1 c) X = o.oracle.venue a X := by
  have e := Pin.fund_home k.shelter (bar_fund k.shelter (lane_bar b h))
  rw [k.venue _ e, k.venue a e]

theorem fair [Wire] [FrameTheory] {r : G.Head.Roll b.page K} {s : Sprite b r}
    {q tests} (ok : o.a.Record s q tests) (k : Shelter o.a)
    {seed d} (a : Authentic o.toJar o.vignette seed d) :
    Fair o :=
  let hx := (screening_valid o).sound
  ⟨⟨hx, a.admission hx, k, ok.toSheetOK, a.lens.geometry, registry (.mk_of ok)⟩,
    a.valid.visible.toCoinage⟩

end

section

open ZoomCalc Engine Engine.Kiln Place
open Elastic Elastic.Symbol G.Head

variable [Request] [Design] [Forecast] [E.Size] [Socket] [Charter]
variable [Touch.Battery] [FrameTheory] [Wire] [Flute] [Boards] [Quill] [Wicket] [Ingot]
variable [Geo.Camera] [G.Bank]
variable [Calder] [World] [Archery] [ClaspTheory] [LabTheory]
variable [FourierTheory] [VentTheory]

theorem control [Zoom] {i z o} (h : Badge i z o) : Control z o := by
  let g := h.honest
  have d := g.package.guide
  have a := g.package.authentic
  have x := running (volume i)
  have r := h.radial x
  have k := h.station x
  obtain ⟨_, _, ok⟩ := d.sprite
  have f := fair ok.toRecord r.shelter a
  refine {
    fair := f
    fixture := fixture g.licence k
    monitor := monitor g.hot g.guarded f.open_ (venue_shift r)
    exit := a.fanfare.exit f.open_.sound
    frames := frames_of_aperture a.lens.geometry.aperture
    quiver := g.quiver
    latch := g.clasp.latch x.1 rfl
    station := k
    security := h.security x
    forecast := h.daily x
    sonar := h.sonar x
    aim_ok := ?_
    handle_ok := ?_
  }
  · have t := (pay_table (b := volume i) (z := z.year) d.x d.page).1
    change 99 * z.year.P 1 ≤ pay (volume i) m at t
    rw [aim]
    linarith only [t, end_large (volume i), penny_pos (volume i)]
  · rw [handle, d.width]
    change 10000 * Campaign.width i.y ≤ i.y.f * i.y.page.v 233.39
    eprice [i.y.pos]

-- Ghost Block marker: like the exit calculation's clients we intend
-- assembly in track context.

theorem makeTheory [Block] [ArcTheory] [IntegrationTheory] [HullTheory]
    [AfterTheory] [Axis.Theory] [Geo.PostTheory] [ElemTheory] [GenericAPI.BoundTheory]
    [BoilerTheory] : Theory where
  leave h := (control h).leave

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Band.Exit.makeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Exit
