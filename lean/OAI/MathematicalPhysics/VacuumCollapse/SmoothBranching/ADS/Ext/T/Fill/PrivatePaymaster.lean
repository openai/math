module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Smear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.RSiloInvoiceGuarantee
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Dawn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Private
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerReceipt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.VintageInvitation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Ward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportRegistry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Spec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeSwoop
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Patch.Refuel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.PrivatePress
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Prism
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial

/-!
# Running the private calibration

Here is the process at the morning of an actual game. We
present it through a route of three staffed cabinets
(`Route`; `Launchpad` uses this for the all-time solver).
And we work through the individual warrants
like opening the sleeve and checking depth clearance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped XPay KArith

/-!
## Crossover kit

Shared setting ("frame") for the private calibration portfolios. The
dossier is for three portfolios

* A: the initially successful disk calibration with pencils C
* X: same pencil group, but an interpolation in the taper
* B: full

Staff them as in `T.Fill.Private.Apron`. Thus any successful metric
and program at the first is a lit play at all three. Stability and
through-charge criteria can be checked pairwise on the stands.
-/

section
open ZoomCalc D D.Studio Patch Disk Sheet Ward Silo.Tabs

variable [Request] [Design] [Forecast] [Block]

structure Setting extends Credit where
  site : Site
  nom : Mass
  world : Score.World

structure Job where
  b : Cabinet
  f : Thread b.toRoster

namespace Setting
variable (r : Setting)

abbrev PA := r.site.lamp.spectrum r.site.D Patch.width
abbrev PS := r.PShore r.PA

def Accepts (P : Weather (Fin 3)) : Prop :=
  Weather.Valid P ∧ ∀ f, Cue r.PA f → Cue P f

structure Good : Prop where
  mz : r.site.mz = r.m
  tariff : Tariff r.toCredit r.world

structure Raw (g : Mass) : Prop where
  regular : r.site.Regular g
  near : Price (hot r.y) (g - r.nom)

theorem sharp_x : Patch.width ≤ r.y.x := by
  change Silver.brass ≤ _
  karith [r.fee_x, Silver.brass_pos]

theorem sharp_pool : Patch.width ≤ r.pool.width :=
  r.sharp_x.trans (by change _ ≤ 20 * _; xpay r.y.pos [])

theorem acceptsA [ArcTheory] [IntegrationTheory] [FourierTheory] : r.Accepts r.PA :=
  ⟨Lamp.spectrum_valid _ _ _, fun _ h => h⟩

theorem acceptsX [RawTheory] : r.Accepts r.PAx := by
  refine ⟨Silver.valid_PAx _, fun f hf => ?_⟩
  have h := Lamp.cue_spectrum.mp hf
  refine Silver.cue_PAx.mpr ⟨h.wide.mono (r.sharp_pool.trans r.width_lower), fun x _ u v ζ => ?_⟩
  have e : (fun t => f (![u, v, ζ t], x)) = fun _ => f (![u, v, 0], x) :=
    funext fun _ => h.tie (by rfl) x
  rw [e]
  exact Arc.const _

theorem glazed : Glazed r.toCredit r.PA Set.univ := by
  intro f hf x _ p arc hp
  exact (Lamp.cue_spectrum.mp hf).wide.hol (0, x) ((Arc.const _).pair arc)
    (fun _ ht => high_prod_iff.mpr ⟨by change High _ (0-0); rw [sub_self]; exact .zero,
      (hp ht).mono (r.sharp_x.trans (by unfold Credit.wall; xpay r.y.pos []))⟩)

end Setting

namespace Job
variable [Pen.Press] [Pen.Chief]
variable (r : Setting) (i : Job)

abbrev book (a : Sky) : Book :=
  ⟨i.b.scene.stage ((), a), i.b.cells, i.b.ink (i.f a)⟩

abbrev sheet : Sheet r.toCredit :=
  ⟨i.b.studio, i.b.look, i.b.drive, i.b.rich 3, i.b.j, i.f⟩

structure Ready (P : Weather (Fin 3)) : Prop where
  year : i.b.y = r.y
  nom : i.b.venue = complex r.nom
  lam : i.b.Λ = r.Λ
  halo : i.b.look.Halo r.y i.b.j i.b.drive
  flashy : i.b.look.Flashy r.y 3 i.b.drive (i.b.rich 3)
  sync (a j) : Lattice r.m j → i.b.studio.Sync a a j ∧ i.b.look.Sync r.y a a j
  deck : i.b.studio.Deck (σ := Unit) Prod.snd (fun _ => tint P)
  record (a) : (i.sheet r).Recorded r.world a (i.book a)
  neat : Thread.Neat r.site i.f

theorem rate (y : Year) (s : i.b.Slot) :
    i.b.studio.offer y 3 i.b.drive s.stamp = Thread.fee y s.batch.1 := by
  classical
  unfold offer Thread.fee
  exact if_congr s.stamp_drive_iff rfl rfl

variable {r i} {g : Mass} {P}

theorem Ready.bid (h : Ready r i P) (m : r.Raw g) (a : Sky) :
    i.b.studio.Bid r.y 3 i.b.drive a (complex g a) (i.f a) where
  g := by
    change Price _ (_ - i.b.venue a)
    rw [h.nom, ← Pi.sub_apply, ← complex_sub]
    exact fun x => price_complex_at.mpr (m.near a x)
  f := by
    rw [← h.year]
    intro s
    exact (h.neat.price _ _).mono (i.rate _ s).le

theorem Ready.marks [RawTheory] (h : Ready r i P) (d : r.Good) (m : r.Raw g)
    (p : r.Accepts P) : (i.sheet r).Marks g P where
  halo := h.halo
  flashy := h.flashy
  lam := h.lam
  sync := h.sync
  symm := m.regular.symm
  width := m.regular.sharp.wide.mono r.sharp_pool
  runs _ := d.mz ▸ m.regular.period _
  paired := h.neat.paired
  fields s := (h.neat.sharp s).wide.mono r.sharp_pool
  repeats a s j hj := h.neat.period a s j (d.mz.symm ▸ hj)
  bid := h.bid m
  valid := p.1
  deck := h.deck
  body k l := p.2 _ (Lamp.cue_spectrum.mpr (m.regular.solid.sharp.entry k l))
  holds s := p.2 _ (Lamp.cue_spectrum.mpr (h.neat.sharp s))

end Job

abbrev edge : Sky := ![0, 0, 1]

omit [Forecast] in
theorem edge_hue : Lamp.hue 0 = Lamp.hue edge := rfl

theorem pin [ArcTheory] (r : Setting) (x : K4) (hx : r.tieZone x)
    (f) (hf : Cue r.PAx f) : f (0, x) = f (edge, x) := by
  have h := (Silver.cue_PAx_iff.mp hf).2 x hx 0 0 0 1
  rwa [show ![(0:K), 0, 0] = 0 by ext i; fin_cases i <;> rfl] at h

/-! ### Route through three portfolios -/

variable [Pen.Press] [Pen.Chief]
variable (r : Setting)

structure Route (A X B : Job) : Prop where
  good : r.Good
  accepts : r.Accepts r.PS
  a : A.Ready r r.PA
  x : X.Ready r r.PAx
  b : B.Ready r r.PS
  pin (x) : r.tieZone x → ∀ t ∈ X.b.look.back,
    ∀ p, ExactPrice 0 p → t 0 (x, p) = t edge (x, p)
  first : (A.book 0).Opens r.toCredit (X.book 0) Set.univ
  last (q) : r.Buffer q → (X.book edge).Opens r.toCredit (B.book 0) (r.upper q)
  glazed : Glazed r.toCredit r.PS r.pool.zone
  ribbon : Ribbon (B.sheet r)
  window {j x} : r.Ask j x →
    B.b.studio.Window r.y B.b.j 0 (B.f 0) (r.slice x) (56 * r.y.p j)

open Channel

structure Varnish (A : Job) (V : Fabric) (g : Mass) : Prop where
  raw : r.Raw g
  clay : RawClay r.toCredit V (g 0)
  price (x) : 0 ≤ r.ann.level x → Price r.trip.q (((A.sheet r).take g 0).F x)

theorem Route.fire [ArcTheory] [IntegrationTheory] [FourierTheory]
    [Invoice.Guarantee] [RawTheory] [Logic.Theory] [HullTheory] [Lucid.LucidTheory]
    {r : Setting} {A X B : Job} (h : Route r A X B)
    {V g} (v : Varnish r A V g) :
    Fire V r.PA (A.sheet r) (B.sheet r) g :=
  have a := h.a.marks h.good v.raw r.acceptsA
  have b := h.b.marks h.good v.raw h.accepts
  { toRawClay := v.clay
    cr := crossover h.good.tariff a.toLit v.price (h.x.marks h.good v.raw r.acceptsX) b.toLit
      (h.a.record 0) (h.x.record 0) (h.x.record edge) (h.b.record 0)
      h.first (fun x hx => ⟨Fill.pin _ x hx, h.pin x hx⟩) h.last
    core := a
    sleeve := b
    glazed := r.glazed
    band := h.glazed
    ribbon := h.ribbon
    window := h.window }

/-! ### Fusing to the untapered disk installation -/

structure Cased (c : Cabin) (V : Fabric) : Prop where
  fit : c.Fit
  site : r.site = c.toSite
  year : c.year = r.y
  nom : c.nom = r.nom
  venue : c.ground 0 = V
  healthy (x) : Healthy (V x)
  peel (x) : x ∈ r.pool.zone → r.nom 0 x = r.ann.gCart x
  far (x) : x ∈ r.pool.zone → Hall.radius x < 4.9
  room (x) : 0 ≤ r.ann.level x → x ∈ c.room 0

namespace Cased

variable {r} {c : Cabin} {V : Fabric} {g : Mass} (h : Cased r c V)
include h

section
omit [Pen.Press] [Pen.Chief]

theorem raw (hg : c.Cool g) : r.Raw g where
  regular := h.site.symm ▸ hg.toRegular
  near := by
    rw [← h.nom, ← h.year]
    exact hg.near h.fit

theorem garden [RawTheory] : Garden r.toCredit V where
  healthy := h.healthy
  body := by
    rw [← h.venue]
    exact (h.fit.regular.sharp.wide.freeze _).mono (r.sharp_x.trans
      (by unfold Credit.wall; xpay r.y.pos []))

theorem clay [RawTheory] (hg : c.Cool g) : RawClay r.toCredit V (g 0) where
  garden := h.garden
  fee := by
    rw [← h.venue]
    refine (hg.close 0).mono ?_
    rw [Cabin.fee, h.year]
    dsimp [Year.cheap, Year.p, Credit.crown]
    xpay r.y.pos []
  outside x hx := by
    refine ⟨?_, fun hz => (h.far x hz).not_ge hx⟩
    rw [← h.venue]
    apply hg.exterior
    intro ht
    have : Hall.radius x < 4 :=
      ht.1.lt (Shadows.ofNat _) (by norm_num)
    exact this.not_ge ((by norm_num : (4 : K) ≤ 4.9).trans hx)
  quiet x hx := by
    rw [← h.peel x hx]
    exact ((h.raw hg).near 0 x).mono (by change 4 * (20 * _) ≤ _; xpay r.y.pos [])

end

theorem varnish [RawTheory] (A : Job) {f} (hg : c.Solution g f)
    (used : ((A.sheet r).take g 0).F = (c.take g f 0).F) :
    Varnish r A V g where
  raw := h.raw hg.cool
  clay := h.clay hg.cool
  price x hx := by
    rw [used]
    refine (hg.price 0 x (h.room x hx)).mono ?_
    rw [Cabin.p, h.year]
    change 56.35 * _ ≤ 56.5 * _
    gcongr
    · dsimp [Year.p]
      xpay r.y.pos []
    · norm_num

end Cased

/-! ### Fitted to a brochure -/

open Silo

omit [Pen.Press] [Pen.Chief]

variable [Geo.Widget] [Relay.Press] [Engine] [Relay.Loom]

structure Worn (b : Brochure) (ink : Coat K KC) : Prop where
  clasp : PreClasp b id (fun _ => ink)
  drive : PreDrive b (fun _ => ink)
  blank (i) : i ∈ cells b.hall.lane .full → i.rank = 0 ∨ i.rank = 4 → ink i = 0

open Rotate Rotate.Iso in
theorem wear [AxK.Theory] {c : Site} {r : Roster} {f} (h : Thread.Neat (b := r) c f)
    (b : Brochure) (hy : r.y = b.slip.year) (hw : Patch.width ≤ r.y.x)
    (ht : b.slip.time.inherited = 1) (hz : c.mz = b.hall.mz)
    {o : Thread.Owner} (dry : Thread.Dry o (f 0))
    (he : ∀ i, i ∈ cells b.hall.lane .full → ∀ v, (b.stave .full i v).wing = o i)
    (enabled : ∀ i k, r.enabled i k → i.rank = 3 ∧ k.2.val = 0) :
    Worn b (r.ink (f 0)) := by
  obtain ⟨y, u, o'⟩ := r
  change y = _ at hy
  subst y
  refine ⟨⟨fun _ _ _ => Thread.ready h hw _ _ _, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i _ _ _ t ht'
    have step : Lattice c.mz (az t 0) := ⟨_, _, rfl,
      by simpa only [ht, one_mul] using ht'.fast, by rw [mul_zero, zero_div]; exact .zero⟩
    convert Thread.moves h 0 i step using 1
    funext x
    rw [az_pos, AxK.rot_zero]
    ext j; fin_cases j <;> simp [AxK.shiftT] <;> rfl
  · intro i _ _ θ hθ
    have step : Lattice c.mz (az 0 θ) := ⟨_, _, rfl,
      by rw [zero_div]; exact .zero, hz.symm ▸ hθ⟩
    convert Thread.moves h 0 i step using 1
    funext x
    rw [az_pos, AxK.shiftT_zero]
  · intro i _ _ l lo hi
    apply Thread.lane_blank
    intro h'
    have hh : ((Pen.Print.staff b.slip.page).batch l).2.val = 0 := (enabled _ _ h').2
    omega
  · intro i hi v e z q s w _ face _ _
    have hs : 0.5 ≤ w.shine q.1 := by
      apply le_of_not_gt
      intro hlo
      exact face.shine ⟨1/4, by norm_num, by
        change _ ≤ (0.75:K) - w.shine _
        rw [map_div₀, map_one, map_ofNat]
        karith [hlo]⟩
    have hw' : w = o i e := congrFun (he i hi v) e
    rw [hw'] at hs ⊢
    exact dry.silent i e z q hs
  · intro i _ hr
    exact Thread.blank f 0 i (fun k hk => by
      rw [(enabled _ _ hk).1] at hr
      exact (by decide : ¬ ((3 : Year.Rank) = 0 ∨ 3 = (4 : Year.Rank))) hr)

end

/-!
## Reading the calibration in a private game

A single tile and a metric, constant along the year's family. We
present criteria by which its calibration feeds the all-time solver.
-/

section

open ZoomCalc Silo Ultra Stage Disk Plate D Channel
open Stage.Scenario

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script]
variable [Desk] [Desk.Compact] [Scenario]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

abbrev coin : Silver := ⟨(y).year, hall.ann, (y).dial, (y).dialPrices.W⟩

structure Capital : Prop where
  weight : coin.Weight
  crowded : Crowded hall.mz
  money : Price 0 hall.lam
  disk : hall.lane ≠ .main
  margin : hall.Margin (y).X (y).x
  d_pos : 0 < hall.d
  time : (y).time.inherited = 1
  birth : (Channel.mk coin weight).Birth

abbrev Capital.rate (k : Capital) : Credit :=
  ⟨⟨coin, k.weight⟩, hall.lam, hall.mz, k.crowded, k.money⟩

open Calendar in
theorem capital (h : (y).age = 0) (d : hall.lane ≠ .main)
    (b : Conditions hall) (w : coin.Weight) (s' : (y).Sequence) : Capital := by
  have e := dw_early (today.early (by rw [h]; decide))
  refine ⟨w, ?_, ?_, d, b.margin today, b.coins.d.pos, inherited_first today h,
    ⟨?_, s'.O_lt_W.le.trans (y).W_le_H⟩⟩
  · have m := b.coins.mz
    rw [ite_eq_right d, e, one_mul] at m
    refine ⟨m.pos.ne', m.exactPrice.inv.price.high ?_⟩
    rw [neg_neg]
    price []
  · refine b.coins.lam.price.mono ?_
    rw [e]
    positivity
  · have p := (y).dial_a
    have q : Price (y).dialPrices.a (1e4 * (1e7 * (y).dial.a)) := by zprice [p]
    have g := (q.high ?_).abs_lt (y).L_price.low
    · rw [abs_of_pos (y).L_pos] at g
      exact (le_abs_self _).trans g.le
    · rw [Slip.prices_a]
      karith [s'.delta_lt_x, (y).pos]

private theorem ok_four (k : Capital) (x : Fin 4 → K) (hx : 0 < hall.level x) :
    0.977 < diskScore x := by
  simp only [diskScore, lt_min_iff]
  refine ⟨by norm_num, lt_of_lt_of_le ?_ (le_max_right ..)⟩
  have hm := k.margin.disk k.disk x hx
  have e : Hall.radius x ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    refine Eq.trans (K.sq_sqrt ?_) ?_
    · exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    · simp [dotProduct, Fin.sum_univ_three, Hall.spatialPart, sq]
  have hh : Hall.radius x ^ 2 ≤ 4 ^ 2 :=
    pow_le_pow_left₀ ((by norm_num : (0:K) ≤ 2).trans hm.1.le) hm.2.le _
  karith [hh, e]

theorem Capital.radius (k : Capital) : 4.9 ≤ 5 - (y).X⁻¹ := by
  have hx := k.margin.X_exact.inv.price.high (show 0 < _ by simpa using k.margin.x_pos)
  have h := hx.abs_lt ((ExactPrice.real (by norm_num : (1:ℝ)/10 ≠ 0)).low)
  rw [map_div₀, map_one, map_ofNat] at h
  rw [abs_of_pos (show (0:K) < 1/10 by norm_num)] at h
  karith [h, le_abs_self (y).X⁻¹]

section
variable [Cast] [Stage.Hand] [Glide.Early] [RSky.Lamp] [NomNow] [Geo.Widget]

abbrev foamHead : ℤ → (Fin 4 → K) → K :=
  (Geo.Widget.flagsK current.print.hall current.print.year).through

def Water : Prop :=
  ∃ f, Geo.Foam hall.ann (y).dial f ∧ f false = foamHead

variable [Relay.Loom]

theorem Water.ask (k : Capital) (h : Water) (v : K) (j : Year.Rank) (x : Fin 4 → K)
    (hx : k.rate.bar ≤ hall.level x)
    (ht : current.through ((j.val : ℤ)-1) v x ≤ 0.977) :
    k.rate.Ask j (hall.level x) := by
  obtain ⟨f, w, e⟩ := h
  change mergeScore hall.lane _ x (foamHead _ x) _ ≤ _ at ht
  unfold mergeScore at ht
  split at ht
  · exact k.birth.ask w (by omega) hx (by rw [e]; exact ht)
  · rw [ite_eq_right k.disk] at ht
    exact ((ok_four k _ (k.rate.bar_pos.trans_le hx)).not_ge ht).elim

variable [Plate.Rules] [Relay.Press] [Engine] [Pen.Press] [Pen.Chief]
  [D.E.Size] [D.G.Maker]

/-! ### Bidders -/

variable {k : Capital}

abbrev tilePlate (t : Tile k.rate) : Plate K := ⟨0, t.finish⟩

/-- Year qualification of our plate; on the entrance directions we
already know which ray was used. -/
structure Polish (t : Tile k.rate) : Prop where
  clad : Plate.Clad ((y).x * c 90) hall y (fun _ => tilePlate t)
  debut : Plate.Debut Plate.Rules.vortex ⟨point.toSite, point.hall, point.almanac⟩
    hall y (tilePlate t).H
  covers (x p) : hall.Scan (y).X (-0.02) x → k.rate.bar ≤ hall.level x →
    p ⬝ᵥ p = 1 → hall.Cone (hall.coneWidth (y).X (-0.02)) x p →
    ExactPrice 0 p ∧ (tilePlate t).target (x, p) = t.finish (x, p) ∧
      t.ray (x, p) = t.graph (x, p)

/-- Entering the calibrated earnings into the solver's book. -/
def Order (k : Capital) (G : Fabric) (i : Book) (W : Score.World) : Prop :=
  ∀ v, ∃ m : Readout, m.Audit G i k.rate W ∧ m.issue G =
    PlainPrize hall.lam current.toTicket (current.ledger v) i.ink G

structure Bid (k : Capital) (t : Tile k.rate) (G : Fabric) (i : Book) (W : Score.World) : Prop where
  gilded : Gilded k.rate venue G
  award : Award G t i W
  worn : Worn current i.ink
  polish : Polish t
  order : Order k G i W

namespace Bid
variable {t : Tile k.rate} {G : Fabric} {i : Book} {W} (b : Bid k t G i W)
include b

theorem passes (v : K) {j : Year.Rank} {x : Fin 4 → K}
    (hs : hall.Scan (y).X (-0.02) x) (ha : k.rate.Ask j (hall.level x)) {p : ℝ}
    (hp : p ≤ 55.8 * (y).year.p j) :
    Tail.Passes (fun _ => G) (fun _ => tilePlate t) (fun _ => i.ink) v x p := by
  obtain ⟨m, check, e⟩ := b.order v
  obtain ⟨q, h⟩ := b.award.payout check (x := x) ha
  unfold Tail.Passes
  rw [← e]
  constructor
  · exact q.mono hp
  · intro u hu hc
    obtain ⟨hu', e', g⟩ := b.polish.covers x u hs ha.depth hu hc
    rw [e']
    exact (h u hu' g).mono hp

theorem buyer [AxK.Theory] (w : Water) :
    Tail.Buyer (fun _ => G) (fun _ => tilePlate t) (fun _ => i.ink) :=
  have p0 (j) : 0 ≤ (y).year.p j :=
    mul_nonneg (mul_nonneg (y).year.f_pos.le (by positivity)) (by positivity)
  { gross := b.gilded.gross rfl k.time k.radius
    price _ := b.gilded.fee
    plate := b.polish.clad
    debut := b.polish.debut
    no_phase _ := rfl
    coat := b.worn.clasp
    drive := b.worn.drive
    blank _ := b.worn.blank
    upper v j x hx hs ht :=
      b.passes v hs (w.ask k v j x hx ht) (mul_le_mul_of_nonneg_right (by norm_num) (p0 _))
    inlet v _ hx _ hs :=
      b.passes v hs (k.rate.ask_zero hx) (mul_le_mul_of_nonneg_right (by norm_num) (p0 _))
    gold _ x hx h _ he :=
      (he (full_admit (r := k.rate.toChannel) (X := x) hx (h.trans k.birth.bar_span) _)).elim
    axial _ t x hx h := b.gilded.toDressed.axial k.birth (X := x) hx h t
    wx v _ _ hp hx h e := b.gilded.toDressed.inlet k.birth v hp hx h e }

end Bid

/-! ### Launching -/

abbrev desk (k : Capital) (c : Patch.Site) (N : Patch.Mass) (W : Score.World) : Setting :=
  ⟨k.rate, c, N, W⟩

/-- The Hamiltonian over the untapered disk admits the ray solution,
with the endurance that it will still work in a blended tile. -/
def Lacquer (k : Capital) (H : FullFn K) : Prop :=
  Glaze k.rate venue H Set.univ →
  ∃ w T, 10 * k.rate.wall ≤ w ∧ Regular w T ∧
    (∀ z ∈ band, z.1 ∈ k.rate.pool.zone → T z = Prize.read venue H z) ∧
    ∀ E, let t : Tile k.rate := ⟨venue, H, E, T⟩
      t.Ready w → Polish t

structure Launchpad (k : Capital) (c : Patch.Site) (N : Patch.Mass) (W : Score.World)
    (A X B : Job) (g : Patch.Mass) : Prop where
  water : Water
  route : Route (desk k c N W) A X B
  varnish : Varnish (desk k c N W) A venue g
  lacquer : Lacquer k ((A.sheet (desk k c N W)).H g 0)
  worn : Worn current (B.book 0).ink
  order (G) : Gilded k.rate venue G → Order k G (B.book 0) W

theorem Launchpad.run [ArcTheory] [IntegrationTheory] [FourierTheory] [AxK.Theory]
    [RawTheory] [Warden.LowTheory] [HullTheory] [Lucid.ScopeTheory]
    [Lucid.LucidTheory] [Studio.BonusTheory] [Logic.Theory]
    [Invoice.Guarantee] [Campaign.SmearTheory]
    [ShellTheory] [ElemTheory] [Cal.ZoomTheory] [Foyer.FrameTheory]
    {c N W A X B g} (h : Launchpad k c N W A X B g) :
    ∃ G p i, Tail.Buyer G p i := by
  have f := h.route.fire h.varnish
  obtain ⟨w, T, hw, hr, hg, lac⟩ := h.lacquer f.glaze
  obtain ⟨G, E, s, r, a⟩ := f.fire (h.route.b.record 0) hw hr hg
  exact ⟨_, _, _, Bid.buyer ⟨s, a, h.worn, lac E r, h.order G s⟩ h.water⟩

end

/-! ### The vortex through the crossover -/

open Ray
variable (k : Capital)

include k in
theorem Capital.clear : 0 < clearance hall :=
  div_pos (mul_pos k.weight.regular.a.pos k.weight.regular.quiet.pos) (by norm_num)

theorem Capital.above (x) (hx : x ∈ k.rate.pool.zone) :
    0 < hall.level x ∧ hall.level x < clearance hall := by
  have a := k.rate.shore hx
  have p : Price Silver.zVal (hall.level x) := k.weight.priceZ a
  refine ⟨k.weight.pos a, ?_⟩
  have ha : hall.ann.a = 1 := k.weight.ann_a
  have b : High Silver.pewter (hall.level x * 10) := by zprice [p]
  unfold clearance
  rw [ha, one_mul, lt_div_iff₀ (by norm_num : (0:K)<10)]
  exact (le_abs_self _).trans_lt ((b.abs_lt k.weight.low_quiet).trans_eq
    (abs_of_pos k.weight.regular.quiet.pos))

abbrev birthDate : Date := ⟨point.toSite, point.hall, point.almanac⟩

variable [Ray.Rule]

theorem Capital.stamped {H T : Fn K} (sh : Shiny birthDate hall y T H)
    (z) (hz : z ∈ band) (hx : z.1 ∈ k.rate.pool.zone) : T z = H z :=
  sh.agrees z (band_subset_slit hz)
    ((neg_neg_of_pos k.clear).trans (k.above _ hx).1).le (.inr (k.above _ hx).2.le)

variable {k}

theorem Capital.mark {t : Tile k.rate} {b : Badge}
    (hb : Plate.Birth Ray.Rule.rule birthDate hall y b)
    (m : Marked b t.ray) (cl : clearance hall ≤ b.frame.lo) :
    Marked b t.finish := by
  have q : 1 ≤ b.frame.q := Reads.one.le hb.link.q (hb.dated.mono fun h => h.q)
  apply m.congr hb
  intro z _ hi _
  apply Eq.symm
  apply t.outside
  intro hp
  exact (k.above _ hp).2.not_ge ((cl.trans
    (le_add_of_nonneg_right (inv_nonneg.mpr (zero_le_one.trans q)))).trans hi.1)

namespace Wash

variable [ElemTheory] [Campaign.SmearTheory] [ShellTheory]
    [Foyer.FrameTheory] [Warden.LowTheory]

variable {t : Tile k.rate}
variable (r : t.Ready ((y).x * c 89))

include r

omit [Ray.Rule] in
open Rotate Rotate.Iso in
theorem move (z) (hz : z ∈ slit) (u v)
    (pair : t.ray (rigid u v z) = t.ray z) :
    t.finish (rigid u v z) = t.finish z := by
  refine r.rigid hz _ u v (fun _ => rigid_mem_band u v) (fun z a => rigid_zoom u v a z) ?_ ?_ pair
  · intro z
    rw [pos_az_eq]
    ext i
    change (AxK.rot v z.1 + Pi.single 0 u : KV 4) i = _
    fin_cases i <;> simp [AxK.shiftT] <;> rfl
  · intro z τ
    rw [azMat_mulVec_eq_rot]
    exact (rot_ktx _ _ _).symm

omit [Ray.Rule] in
theorem rot' (z) (hz : z ∈ slit) (θ)
    (pair : t.ray (rot θ z) = t.ray z) :
    t.finish (rot θ z) = t.finish z := by
  rw [← rigid_rot] at *
  exact move r z hz _ _ pair

variable (sh : Shiny birthDate hall y t.ray t.graph)
include sh

theorem periods : Periods hall y (fun _ => t.finish) where
  round _ u hu _ z hz := by
    rw [← rigid_shift]
    apply move r z hz
    rw [rigid_shift]
    exact sh.time u (k.time ▸ hu.fast) z hz
  spin _ θ h z hz := rot' r z hz θ (sh.spin _ h z hz)

theorem debut : Debut Ray.Rule.rule birthDate hall y t.finish where
  main e := (k.disk e).elim
  disk _ := by
    obtain ⟨b, hb, m, cl, ax⟩ := sh.badge
    exact ⟨b, hb, k.mark hb m cl, fun z hz _ hc θ => rot' r z hz θ (ax z hz (.inr hc) θ)⟩

variable [Plate.Theory]

omit sh [Ray.Rule] in
theorem valid : Valid ((y).x * c 90) (tilePlate t) :=
  have hz := Valid.zero (w := (y).x*c 90) (by xpay (y).pos [])
  ⟨hz.mix, r.result.mono (by xpay (y).pos []), hz.safe⟩

theorem clad : Clad ((y).x * c 90) hall y (fun _ => tilePlate t) where
  works := (valid r).const
  mix_periods := ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  graph_periods := periods r sh
  compact _ _ _ _ := rfl
  neat v := by
    apply Theory.special_neat (valid r).mix.joint _ v
    refine Theory.neat_zero.mono ?_
    rw [tight, ite_eq_right k.disk]
    exact pow_nonneg k.d_pos.le _
  axial _ z hz _ he θ := by
    obtain ⟨_, _, _, _, ax⟩ := sh.badge
    exact rot' r z hz θ (ax z hz (.inl he) θ)

theorem polish [Rules] (e : Rules.vortex = Ray.Rule.rule) : Polish t where
  clad := clad r sh
  debut := e.symm ▸ debut r sh
  covers x p _ hx hp hc := by
    have hz : (x, p) ∈ band := sphere_subset_band hp
    have slit := band_subset_slit hz
    refine ⟨hz, ((valid r).read.still slit (Filter.Eventually.of_forall fun _ => rfl)).2, ?_⟩
    apply sh.agrees _ slit ((neg_nonpos.mpr k.clear.le).trans (k.rate.bar_pos.le.trans hx))
    left
    exact ⟨hc.1, hc.2.trans (by
      unfold Hall.coneWidth
      gcongr
      · exact k.margin.X_pos.le
      · norm_num)⟩
end Wash

theorem lacquer [ElemTheory] [Campaign.SmearTheory] [ShellTheory] [Foyer.FrameTheory]
    [Warden.LowTheory] [Plate.Theory] [Rules] (e : Rules.vortex = Ray.Rule.rule)
    (H : FullFn K)
    (ray : Glaze k.rate venue H Set.univ →
      ∃ T, Shiny birthDate hall y T (Prize.read venue H)) :
    Lacquer k H := by
  intro g
  obtain ⟨T, h⟩ := ray g
  exact ⟨_, T, by change 10 * ((y).x * _) ≤ _; xpay (y).pos [],
    h.regular, k.stamped h, fun _ r => Wash.polish r h e⟩

end

/-!
## Honoring charges

The packets on a ledger witness the calibration. Here we show how to
prepare the credentials both for use on stage during calibration
and for claiming the final award:

* tariff, warrants for opening books and obtaining payment
  (clearance per packet)
* taking delivery on the calibration.
-/

section

open ZoomCalc Silo D D.Studio Channel Invoice

variable [Request] [Design] [Forecast] [Block]

namespace Credit

variable (r : Credit)

/-- The world for billing surrogates uses the studio rim; when we
finish we restrict to the full band. -/
abbrev tariffWorld : Score.World :=
  { Bundle.rateWorld r.Λ r.y with Ω := rim r.y }

theorem tariff : Tariff r r.tariffWorld where
  budget := by
    change 56.35 * _ ≤ _ * _
    dsimp [Year.p]
    xpay r.y.pos []
  width := by
    change _ ≤ _ * _
    unfold Disk.Silver.width
    xpay r.y.pos []
  view := rfl

abbrev stage (c : Patch.Site) (N : Patch.Mass) : Setting :=
  ⟨r, c, N, r.tariffWorld⟩

theorem refines : r.tariffWorld.Refines (Bundle.rateWorld r.Λ r.y) :=
  ⟨rfl, fun _ => rim_thick r, le_rfl, le_rfl, le_rfl⟩

end Credit

variable [Pen.Press] [Pen.Chief]

open Patch Ward in
theorem cashier [CrewTheory] [HaloTheory] [RawTheory]
    (r : Credit) (c : Site) (N : Mass) (i : Job) {P}
    (h : i.b.Open)
    (deck : i.b.studio.Deck (σ := Unit) Prod.snd (fun _ => Sheet.tint P))
    (year : i.b.y = r.y)
    (nom : i.b.venue = complex N)
    (lam : i.b.Λ = r.Λ)
    (rank : i.b.k = 3)
    (sync : ∀ a j, Lattice r.m j → i.b.Facing a a j)
    (neat : Thread.Neat c i.f) :
    i.Ready (r.stage c N) P where
  year := year
  nom := nom
  lam := lam
  halo := year ▸ h.halo
  flashy := rank ▸ year ▸ h.flashy
  sync a j w := ⟨h.sync (sync a j w), year ▸ h.sync_look (sync a j w)⟩
  deck := deck
  neat := neat
  record a g m := by
    have t : Take.Audible i.b.y ((i.sheet (r.stage c N)).take g a) :=
      ⟨m.fine a, year.symm ▸ m.warm a, m.tsymm a⟩
    have w : i.b.world = r.tariffWorld := by rw [Cabinet.world, year, lam]
    have a := h.answer t
    rw [w, Cabinet.ledger, year, m.g0] at a
    exact a

open Book

omit [Pen.Chief] in
theorem Book.Casts.opens {i j : Book} (h : Casts i j) {r U}
    (stable : ∀ c ∈ i.cells, (j.panel r c).snap.Stable U)
    (dark : ∀ c ∈ j.cells, c ∉ i.cells → Book.Dark (j.stave c) U) :
    i.Opens r j U :=
  ⟨h, stable _, dark _⟩

def Printed (i j : Book) : Prop :=
  Casts i j ∧ j.cells ⊆ i.cells

theorem Printed.align {i j : Book} {r W}
    (h : Printed i j) (v : (i.ledger r).Visible W) :
    Align W Set.univ (i.ledger r) (j.ledger r) := by
  refine Align.cells (fun _ a b => (b (h.1.cells a)).elim) (fun _ a b => (b (h.2 a)).elim) ?_
  intro c hi _
  have s : (i.panel r c).Same (j.panel r c) :=
    ⟨rfl, rfl, h.1.leaflet, h.1.base, h.1.stave hi, h.1.glass hi⟩
  exact Align.pair (.pen (s.pair (congrFun h.1.ink _) (.univ _) (v _ (i.mem _ hi))))

omit [Pen.Chief] in
theorem Printed.opens {i j : Book} (h : Printed i j) (r : Credit) :
    i.Opens r j Set.univ :=
  h.1.opens (fun _ _ _ _ _ _ => trivial) (fun _ a b => (b (h.2 a)).elim)

/-! ### Looking after the footprints

The two types of packets are handled separately at the interface
to geometry. We need two things:

* the warrants for opening the sleeve above the buffer (crossing);
* the depth-dependent warrants for opening a window (payment tier).

Here we put the geometry to use.
-/
namespace Watch
open D.Geo D.Scope

variable (r : Credit)

/-- What we'll need about ring chords on the disk. -/
structure Chord (i : Year.Cell) (w : Wing K) : Prop where
  rank : i.rank = 3
  swoop {x y} : Swoop w x y → 0 ≤ r.ann.level y →
    r.ann.level x ≤ 3 * r.dial.Hdiam → r.ann.level y ≤ r.ann.level x
  canvas {a} : 0 < w.shine a.1 → 0 < w.canvas a →
    0.5 * r.dial.Hdiam < r.ann.level (w.chart.pos a) → w.canvas a = 1

def ShorePacket (i : Year.Cell) (w : Wing K) : Prop :=
  i.rank.val ≤ 2 ∧ ∃ f, Tide r.ann r.dial f (row i) false w

abbrev wings (b : Cabinet) (i : Year.Cell) : Bool → Wing K :=
  ((b.lobby 0).stave i).wing

/-- The two portions of the sleeve. -/
structure Guard (b : Cabinet) (C : Finset Year.Cell) : Prop where
  birth : r.Birth
  openB : b.Open
  year : b.y = r.y
  chord {i} : i ∈ b.cells → i ∈ C → ∀ e, Chord r i (wings b i e)
  shore {i} : i ∈ b.cells → i ∉ C → ∀ e, ShorePacket r i (wings b i e)

namespace Guard
variable {r} {b : Cabinet} {i : Year.Cell} {C} (g : Guard r b C)
include g

section
omit [Pen.Press] [Pen.Chief]

theorem fenced {a} (p : r.Buffer a) (hi : i ∈ b.cells) (hc : i ∈ C) (e) :
    Fenced (wings b i e) (r.upper a) := by
  intro x y sw hx
  by_cases hy : r.ann.level y ≤ 3 * r.dial.Hdiam
  · exact Fuzzy.trans_right hx ((g.chord hi hc e).swoop sw (p.pos hx).le hy)
  · exact Fuzzy.of_le (by karith [p.2, hy, r.weight.fee_pos])

theorem dark {a} (p : r.Buffer a) (hi : i ∈ b.cells) (hc : i ∉ C) (e) :
    Scope.Dark (wings b i e) (r.upper a) := by
  intro x hx
  obtain ⟨_, _, t⟩ := g.shore hi hc e
  exact Channel.dark g.birth t (p.floor hx)

theorem room {U} (p : Room r.toSilver.width U) (l : Year.Cell) :
    Room ((b.y.key l).w 0) U := p.mono (by
  rw [g.year]
  exact le_trans (by unfold Disk.Silver.width; xpay r.y.pos []) (r.y.width_bounds _ _).1)

end

variable [HaloTheory] [Stave.Theory]

theorem stable {a} (p : r.Buffer a) (hi : i ∈ b.cells) (hc : i ∈ C) :
    (b.snap 0 i).Stable (r.upper a) :=
  (g.openB.snap_ready 0 hi).stable_of_fenced (g.room p.wide i) (g.fenced p hi hc)

theorem no_face {a} (p : r.Buffer a) (hi : i ∈ b.cells) (hc : i ∉ C) :
    Book.Dark ((b.lobby 0).stave i) (r.upper a) :=
  fun e _ _ face hx => (g.openB.snap_ready 0 hi).not_face_of_dark
    (g.room p.wide i) (g.dark p hi hc e) hx face

omit g in
theorem opens {B : Job} {x : Book}
    (g' : Guard r B.b x.cells) (h : Book.Casts x (B.book 0)) {a} (p : r.Buffer a) :
    x.Opens r (B.book 0) (r.upper a) := by
  refine h.opens ?_ (fun _ => g'.no_face p)
  intro l hl
  unfold Book.panel
  rw [← g'.year]
  exact g'.stable p (h.cells hl) hl

variable [Campaign.SmearTheory]

theorem free {j x} (a : r.Ask j x) (hi : i ∈ b.cells) (le : i.rank ≤ j)
    {e z t} (hx : (wings b i e).hit z t ∈ r.slice x)
    (face : ((b.lobby 0).stave i).Face e z t) :
    (wings b i e).canvas t = 1 := by
  obtain ⟨_, rich, pitch⟩ := (g.openB.snap_ready 0 hi).footing
  have w : Room r.pool.width (r.slice x) := fun _ => r.slice_wide a.arg
  have m := g.room (w.mono r.width_lower) i
  by_cases hc : i ∈ C
  · have c := g.chord hi hc e
    rw [c.rank] at le
    have d := (face.lamp rich).2.high pitch
    have y : (wings b i e).chart.pos t ∈ r.slice x := (m.eq d).mp hx
    exact c.canvas ((by norm_num : (0:K)<1/2).trans_le face.illum.shine)
      ((by norm_num : (0:K)<1/10).trans_le face.illum.canvas)
      (by karith [a.depth_high y.1 le, r.weight.fee_pos])
  obtain ⟨tier, _, tide⟩ := g.shore hi hc e
  have whole : Whole (wings b i e) (r.slice x) :=
    fun _ => a.whole g.birth tide (by rw [tier_row _ tier]; exact_mod_cast Fin.le_def.mp le)
  exact whole.canvas m (rich.pen e) pitch face.illum hx

structure Whiteness (b : Cabinet) (U : Set K4) (q : ℝ) : Prop where
  wide : Avg.Wide (b.y.x * c 75) U
  cap : q ≤ 0.99 * b.y.cap
  check (l) : l ∈ b.cells →
    (∀ e z t, (wings b l e).hit z t ∈ U → ((b.lobby 0).stave l).Face e z t →
      0.45 ≤ (wings b l e).canvas t) ∨ q ≤ gain b.y l.rank

theorem white {j x} (a : r.Ask j x) : Whiteness b (r.slice x) (56 * r.y.p j) where
  wide _ hx _ hy := r.slice_wide a.arg hx (disc_anti (by
    rw [g.year]
    change 20 * _ ≤ _
    xpay r.y.pos []) hy)
  cap := by rw [g.year]; eprice [r.y.pos, j.isLt]
  check i hi := by
    rcases le_or_gt i.rank j with le|gt
    · left
      intro e z t hx face
      rw [g.free a hi le hx face]
      norm_num
    · right
      rw [g.year]
      have pow : (10^32 : ℝ)^j.val * 10^32 ≤ (10^32 : ℝ)^i.rank.val := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) gt
      have d : r.y.p j * 10^32 ≤ r.y.p i.rank := by
        unfold Year.p
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left pow (by xpay r.y.pos [])
      change _ ≤ 0.99 * (_ / _)
      have p : 0 ≤ r.y.p j := mul_nonneg (by xpay r.y.pos []) (by positivity)
      karith [d, p]

end Guard
end Watch

/-! ### Reading -/

open Ultra Stage Stage.Scenario

variable [Aperture] [Vista] [Bell] [AlmanacTables] [Script]
variable [Desk] [Desk.Compact] [Scenario]
variable [Cast] [Stage.Hand] [Glide.Early] [RSky.Lamp] [NomNow] [Geo.Widget]
variable [Relay.Press] [Disk.Engine]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

abbrev printBook (f : Coat K KC) (v : K) : Book where
  stage := ⟨(y).leaflet, current.lobby .full v⟩
  cells := cells hall.lane .full
  ink := f

abbrev query (f : Coat K KC) (G : Fabric) : Bundle where
  toCall := Call.plain current.toTicket
  l := current.ledger
  l' := current.ledger
  Λ := hall.lam
  coat := fun _ => f
  g := fun _ => G

variable [Relay.Loom]

structure Delivery (i : Book) : Prop where
  printed (v) : Printed (printBook i.ink v) i
  worn : Worn current i.ink

variable {k : Capital} {c : Patch.Site} {N : Patch.Mass}
  {A X B : Job}

abbrev input (k : Capital) := k.rate.stage

theorem Route.delivery [AxK.Theory]
    (r : Route (input k c N) A X B)
    (p : ∀ v, Printed (printBook (B.book 0).ink v) (B.book 0))
    (d : Thread.Dry (fun i => ((B.book 0).stave i).wing) (B.f 0))
    (e : ∀ i z, B.b.enabled i z → i.rank = 3 ∧ z.2.val = 0) :
    Delivery (B.book 0) :=
  ⟨p, wear r.b.neat current r.b.year (r.b.year.symm ▸ Setting.sharp_x _) k.time r.good.mz d
    (fun _ hi v => congrArg Stave.wing ((p v).1.stave hi)) e⟩

theorem Delivery.nom (d : Delivery (B.book 0))
    (r : Route (input k c N) A X B) (v : K) : (current.ledger v).nom = N 0 := by
  refine (d.printed v).1.base.trans ?_
  ext x i j
  apply KC.ofK_injective
  change B.b.venue 0 x i j = _
  rw [r.b.nom]
  rfl

variable {g : Patch.Mass} {G : Fabric}

theorem Delivery.ready [RawTheory] [Warden.LowTheory] [AxK.Theory] (d : Delivery (B.book 0))
    (r : Route (input k c N) A X B)
    (v : Varnish (input k c N) A venue g)
    (h : Gilded k.rate venue G) :
    (query (B.book 0).ink G).Ready false where
  slow := le_rfl
  fast := Finset.empty_subset _
  empty e := by cases e
  lambda := k.money
  healthy _ x := (v.clay.garden.healthy x).transfer (h.symm x)
    ((h.fee x).high (k.rate.ball_pos.trans_le k.rate.ball_crown))
  width := (h.gross (a := hall) rfl k.time k.radius).width.mono (by
    change (y).x * _ ≤ (y).year.B0
    xpay (y).pos [])
  coat i hi := d.worn.clasp.ready i hi 0
  now _ u x := by
    change Price _ (G x - (current.ledger u).nom x)
    rw [d.nom r]
    apply Price.sub_trans
    · exact (((h.fee x).sub_trans (v.clay.fee x).sub_symm).mono
        (by change k.rate.y.tol ≤ k.rate.y.f * _; xpay k.rate.y.pos []))
    · exact (v.raw.near 0 x).mono
        (by change k.rate.y.tol ≤ hot k.rate.y; xpay k.rate.y.pos [])
  ahead h := (Finset.not_nonempty_empty h).elim
  warm h := (Bool.false_ne_true h).elim

variable [D.E.Size] [D.G.Maker] [Foyer.Seal]

variable [D.G.Office] [Foyer.ReceiptTheory]

theorem Delivery.order [OneTable]
    {i : Book} (d : Delivery i)
    (h : (query i.ink G).Ready false) :
    Order k G i k.rate.tariffWorld := by
  let b := query i.ink G
  have q : b.Quote id (y).time (y).year :=
    OneTable.annual.short ⟨.inl rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩ rfl rfl h rfl
  intro v
  have e : b.invoice v = (printBook i.ink v).ledger k.rate := by
    rw [Bundle.invoice, Call.invoice, show b.fast = ∅ from rfl, Ledger.year_empty]
    rfl
  have a := e ▸ q.invoice v
  have l := e ▸ q.visible v
  exact ⟨⟨b.E v, b.H v, b.world (y).year, (printBook i.ink v).ledger k.rate⟩,
    ⟨k.rate.refines, k.rate.tariff.budget, Set.Subset.rfl,
      a, (d.printed v).align l, _, _, q.film.frame v⟩, rfl⟩

theorem launchpad [Plate.Rules] [OneTable] [AxK.Theory] [RawTheory] [Warden.LowTheory]
    (w : Water)
    (r : Route (input k c N) A X B)
    (d : Delivery (B.book 0))
    (v : Varnish (input k c N) A venue g)
    (o : Lacquer k ((A.sheet (input k c N)).H g 0)) :
    Launchpad k c N k.rate.tariffWorld A X B g :=
  ⟨w, r, v, o, d.worn, fun _ h => d.order (d.ready r v h)⟩

end

/-!
## Private birth calibration

Here we do the private calibration (ADS `tprivate`) at the actual
morning of a disk game.

* Staff each of the vintage's cabinets.
* Put sharp agreement, then the two sector geometries to work in
  the two crossing steps.
* Use the short chords' footprints for through-depth clearance.
* Assemble and run the calibration. Here we connect to disk geometry,
  rescue solution and ray portrait.
-/

section
open ZoomCalc D D.Studio Patch Disk Silo Silo.Tabs Watch
open Ultra Stage Stage.Scenario

variable [Request] [Design] [Forecast] [Block]

private theorem casts (i j : Book) (cells : i.cells ⊆ j.cells) (ink : i.ink = j.ink)
    (leaf : i.stage.leaflet = j.stage.leaflet) (lobby : i.stage.lobby = j.stage.lobby) :
    Book.Casts i j :=
  ⟨cells, ink, leaf, by rw [lobby],
    fun _ => by unfold Book.stave; rw [lobby], fun _ => by rw [lobby]⟩

namespace Birth

variable [Bell] [AlmanacTables] [Script]
variable [Desk] [Desk.Compact] [Scenario]

attribute [local instance] Scenario.calendar

variable [Relay.Press] [Engine]

theorem fits : Thread.Fits (roster .ca) full :=
  fun i z => (enabled_iff .cb i z).trans (enabled_iff .ca i z).symm

variable [Aperture] [Vista] [Glide.Loop]

namespace Store
variable (s : Store)

abbrev setup (k : Capital) := input k (site s.j s.lamp) (nom s.key)

abbrev Yarn := Thread (roster .ca)

abbrev caJob (f : Yarn) : Job := ⟨s.cab .ca, f⟩
abbrev xJob (f : Yarn) : Job := ⟨s.cab .ax, f⟩
abbrev bJob (f : Yarn) : Job := ⟨s.cab .cb, Thread.fill fits f⟩

variable [Ridge] [Glide.Early] [Geo.Widget]

/-- Short-chord geometry. -/
abbrev Waterline : Prop := nowTicket.vintage.Swash

omit [Relay.Press] [Engine] [Glide.Loop] [Ridge] in
theorem water [RSky.Lamp] [Cast] [Stage.Hand] [NomNow] (w : Waterline) : Water :=
  ⟨_, w.foam, rfl⟩

variable [Pen.Press] [Pen.Chief]

structure Station (g : Mass) (f : Yarn) : Prop extends s.Admit where
  water : Waterline
  rescue : s.cabin.Solution g f

namespace Station
variable {s} {g : Mass} {f : Yarn} (d : s.Station g f)
include d

/-! ### Reusing the program -/

theorem neat : Thread.Neat (site s.j s.lamp) f where
  paired := d.rescue.paired
  sharp := d.rescue.sharp
  period := d.rescue.period
  price a i := (d.rescue.bid a).f i |>.mono ((s.caJob f).rate _ i).ge

theorem dry : (s.bJob f).b.Pearly 0 ((s.bJob f).f 0) := by
  have a : s.bright.Pearly 0 (f 0) := (d.rescue.clean 0).pale
  refine Thread.Dry.fill a fits _ ?_
  intro i hi e
  have q := d.shot hi
  change Thread.Trim ((s.camera i).wing .ca 0 e) ((s.camera i).wing .cb 0 e)
  intro p a b
  exact ⟨(q.shine ..) ▸ a, b.trans (q.canvas ..), q.pos ..⟩

theorem printed :
    Printed ((s.caJob f).book 0) ((s.xJob f).book 0) :=
  ⟨casts _ _ le_rfl rfl rfl d.start.symm, le_rfl⟩

theorem last :
    Book.Casts ((s.xJob f).book edge) ((s.bJob f).book 0) := by
  refine casts _ _ (Pass.cells_C .cb) ?_ rfl d.finish
  refine Eq.trans ?_ (Thread.ink_fill fits f 0).symm
  exact congrArg (roster .ca).ink (Thread.tie d.neat edge_hue.symm)

/-! ### Using the sleeve -/

theorem guard (k : Capital) : Guard k.rate (s.cab .cb) C where
  birth := k.birth
  openB := d.ready _
  year := rfl
  chord {i} _ hi e := by
    have q := d.shot hi
    refine ⟨q.rank, q.swoop _ _, fun h l v => ?_⟩
    by_contra hc
    exact v.not_ge (q.danger .cb _ _ _ h l hc)
  shore {i} hi hc e := by
    have q := (Passport.inner_or_outer hi).resolve_right hc
    have low := (Passport.mem_inner.mp q).2
    have hi' : i ∈ nowTicket.vintage.cells :=
      ((mem_cells_inner (sector_inner.mpr low)).mp hi).1
    change ShorePacket k.rate i ((s.camera i).wing .cb 0 e)
    rw [d.deck.inner low]
    exact ⟨by omega, _, d.water.tide hi' (nowTicket.vintage.eligible false i e)⟩

variable [RawTheory] [CrewTheory] [HaloTheory]

theorem ready' (k : Capital) (p : Pass) {f'}
    (neat : Thread.Neat (b := roster p) (site s.j s.lamp) f') :
    Job.Ready (s.setup k) ⟨s.cab p, f'⟩ (s.weak p) :=
  cashier k.rate _ _ _ (d.ready p) (d.played p Unit) rfl rfl rfl rfl (d.facing p) neat

variable [ArcTheory] [AxK.Theory] [Glide.Cap] [Glide.Echo] [Glide.Loop.Layout] [Forecast.Ready]
variable [Stave.Theory] [Campaign.SmearTheory]

theorem route (k : Capital) : Route (s.setup k) (s.caJob f) (s.xJob f) (s.bJob f) where
  good := ⟨rfl, k.rate.tariff⟩
  accepts := ⟨(d.strong .cb).valid, fun _ h =>
    (d.chalice.cue d.toHome .cb h).sub (Pass.spwx_sub .cb s.j s.lamp)⟩
  a := d.ready' k .ca d.neat
  x := d.ready' k .ax d.neat
  b := d.ready' k .cb (d.neat.fill fits)
  pin x hx _ hb p hp := Fill.pin (s.setup k) x hx _ ((d.hue .ax (by nofun) _ hb).cue hp)
  first := d.printed.opens _
  last _ := Guard.opens (d.guard k) d.last
  glazed _ h _ hx :=
    ((Silver.cue_PShore.mp h).2.hol k.weight d.fluid (k.rate.shore hx) _).mono
      (disc_anti k.rate.width)
  ribbon _ _ hx hp b hb := d.ribbon b hb 0 (k.rate.shore hx) hp
  window a := by
    have w := (d.guard k).white a
    exact (d.ready .cb).pearly_window w.wide w.cap d.dry w.check

theorem delivery [RSky.Lamp] [Cast] [Stage.Hand] [NomNow] [Relay.Loom]
    [Warden.Archive] [Warden.Now] (k : Capital) :
    Delivery ((s.bJob f).book 0) :=
  (d.route k).delivery
    (fun v => ⟨casts _ _ le_rfl rfl rfl (d.current_lobby v).symm, le_rfl⟩)
    d.dry (fun _ _ hi => ⟨(d.shot hi.2.1).rank, hi.2.2⟩)

end Station

/-! ### The working room -/

variable [Glide.Cap] [Glide.Echo] [Entry] [Warden.LowTheory] [Warden.RepairTheory]

theorem cased (p : s.Admit) (k : Capital) : Cased (s.setup k) s.cabin Scenario.venue where
  fit := p.fit
  site := rfl
  year := rfl
  nom := rfl
  venue := ground_hue_zero _ (by ext i; fin_cases i <;> rfl)
  healthy := p.toHome.healthy_venue
  peel x hx := by
    apply p.toHome.nom_quiet
    obtain ⟨a, b⟩ := k.above x hx
    change _ < hall.ann.a * _ / _ at b
    rw [show hall.ann.a = 1 from k.weight.ann_a, one_mul] at b
    change |hall.level x| ≤ hall.ann.quiet / 3
    rw [abs_of_pos a]
    karith [a, b]
  far x hx := ((k.margin.disk k.disk x (k.above x hx).1).2).trans (by norm_num)
  room _ := p.toHome.zero_room

end Store
end Birth
end

/-! ### Bringing the calibration into the disk game -/

section
open ZoomCalc D D.Studio Patch Disk Silo
open Ultra Stage Stage.Scenario
open Birth

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script] [Cast] [Plate.Rules]
variable [Glide.Early] [RSky.Lamp] [NomNow] [Geo.Widget] [Relay.Press] [Relay.Loom] [Engine]
variable [Pen.Press] [Pen.Chief] [E.Size] [G.Maker]

variable [Foyer.Seal] [G.Office] [Ray.Rule] [J.Ray.Rule] [Ridge] [Glide.Loop] [Glide.Cap] [Warden.Archive]

variable [ArcTheory] [IntegrationTheory] [FourierTheory] [AxK.Theory]
variable [ElemTheory] [Cal.ZoomTheory] [HullTheory] [RawTheory] [Logic.Theory]
variable [Warden.LowTheory] [Warden.RepairTheory] [Lucid.ScopeTheory] [Lucid.LucidTheory]
variable [Stave.Theory] [Invoice.Guarantee] [BonusTheory] [Campaign.SmearTheory]
variable [Plate.ShellTheory] [Foyer.FrameTheory] [Foyer.ReceiptTheory]
variable [CrewTheory] [HaloTheory] [Forecast.Ready] [Glide.Echo] [Glide.Loop.Layout]
variable [OneTable] [Warden.Now] [Entry] [Plate.Spec] [Plate.Theory]
variable [FrontTheory] [Glide.Safe] [Crisis] [Geo.Ward] [Geo.Scallops]

attribute [local instance] Scenario.calendar

variable [Radii.Spec] [RawFamily] [Ell.KRespond] [Glide.Fleet]
variable [Table] [Bridge.Gear] [Open] [Ray.Dawn]

public theorem production : Private where
  offer := by
    intro z _ _ _ _ age disk
    have u := Calendar.zoom (Calendar.today.early (by rw [age]; decide))
    subst z
    obtain ⟨j, h⟩ : ∃ j, Home j := by
      cases e : lane
      · exact (disk e).elim
      · exact ⟨_, e, age⟩
    obtain ⟨c, p⟩ := Open.available _ h
    let s := shop j c
    have k := capital age disk FrontTheory.conditions h.weight Passport.fresh_now.seq
    obtain ⟨g, f, solution⟩ := Crisis.solve s.cabin p.fit
    have d : s.Station g f := ⟨p, Passport.fresh_now.swash, solution⟩
    have v := (s.cased p k).varnish (s.caJob f) solution rfl
    have r := d.route k
    refine (launchpad (Store.water d.water) r (d.delivery k) v ?_).run
    refine lacquer Plate.Spec.vortex _ (fun glaze => ?_)
    have glint := (d.rescue.plays d.fit).glint r.a.halo
      (fun _ => d.lucid) (fun a i hi => (r.a.sync a i hi).2)
    refine Ray.Dawn.dawn h d.chalice _ glint ?_ glaze.quadratic.central
    rw [show (1e6 : ℝ) = 1000000 by norm_num]
    exact v.clay.garden.frame glaze

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Fill.production

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill
