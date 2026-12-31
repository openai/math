module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStageContracts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.FoyerFacing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastChorus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStage.Petition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomPalaceStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetCoin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastLamp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# The first appointment

Occupation arguments and licensing for Station's dawn appointment,
starting with credits for the packet calls at dawn.
Then `trunk_first`: transfer to the beginning of the compact
renewal step. See AdS `rell`, `rattach`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStage

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

section
open Ultra ZoomCalc Radial Crew Station

open Marshal Relay Ext.Stage Radial.Stage Silo Crown Zones AxK Ell

variable [Request] [Design] [Forecast] [Block]

/-! ## Reading packet calls at relay cells -/

section

variable [Zoom] [Press]
open D.Scope

/-- The stave is in the wallet's register. -/
def Listed (s : Stave K) (b : Brochure) (v : K) (j : Year.Rank) : Prop :=
  ∃ crop a, a ∈ Press.cells crop ∧ a.rank = j ∧ s = Wallet.stave b v crop a

variable {r : Stave K} {b : Brochure} {v : K} {j : Year.Rank} {U : Set Point}

omit [Block]
theorem Listed.alive (h : Listed r b v j) {e x} (hx : D.Geo.Lamp (r.wing e) x) :
    Wallet.alive b v j x := by
  rcases h with ⟨crop, a, ha, rfl, rfl⟩
  exact ⟨crop, a, ha, rfl, .inr ⟨e, hx⟩⟩

theorem Listed.dark (h : Listed r b v j) (exp : Wallet.expires b v j U)
    (e) : Dark (r.wing e) U :=
  fun _ hx hx' => exp hx (h.alive hx')

theorem Listed.fenced (h : Listed r b v j) (secure : Wallet.secure b v j U)
    (e) : Fenced (r.wing e) U := by
  rcases h with ⟨crop, a, ha, rfl, rfl⟩
  exact fun _ _ move => secure ⟨crop, a, ha, rfl, e, move⟩

theorem Listed.smooth (h : Listed r b v j) (clear : Wallet.clear b v j U)
    (e) : Smooth (r.wing e) U := by
  rcases h with ⟨crop, a, ha, rfl, rfl⟩
  intro p light shine warm thin hx
  exact clear hx ⟨crop, a, ha, rfl, e, p, light, shine, warm, thin, rfl⟩

end

section

omit [Forecast] [Block] in
theorem is_relay {a : Year.Cell} (rank : 3 ≤ a.rank) :
    sector .main a = .relay :=
  sector_relay.mpr ⟨rank, rfl⟩

variable [Zoom] [Press] [T.Disk.Engine] [D.Geo.Widget]
theorem relay_stave (b : Brochure) (hl : b.hall.lane = .main)
    (q : Survey) (a) (rank : 3 ≤ a.rank) (v) :
    b.stave q a v = Wallet.stave b v q.crop a := by
  rw [Brochure.stave, Ticket.stave, hl, is_relay rank]

theorem listed (b : Brochure) (hl : b.hall.lane = .main)
    {q a} (ha : a ∈ cells .main q) (rank : 3 ≤ a.rank) (v) :
    Listed (b.stave q a v) b v a.rank :=
  ⟨_, _, (mem_cells_relay (is_relay rank)).mp ha, rfl, relay_stave _ hl _ _ rank _⟩

end

/-! ## Numerical bridges at dawn -/

section

omit [Request] [Design] [Forecast] [Block]
variable [Zoom] [Grain]

theorem seed_low : Low 0 (K.real Grain.p) :=
  (ExactPrice.real Grain.pos.ne').low

theorem ep_low : Low 0 (K.real Grain.ep) :=
  (ExactPrice.real Grain.ep_pos.ne').low

theorem seed_small : K.real Grain.p ∈ Set.Ioc (0 : K) 0.1 := by
  refine ⟨?_, ?_⟩
  · simpa using K.real_strictMono Grain.pos
  · have h : Grain.p ≤ 1/10 := Grain.tiny.trans (by norm_num)
    have hh := K.real_strictMono.monotone h
    rw [map_div₀, map_one, map_ofNat] at hh
    karith [hh]

end

variable [Bell] [Aperture] [Vista] [T.Glide.Early]

theorem dawn_year : dawn.slip.year = openingYear := by
  change (Dawn.slip .main).year = _
  unfold Slip.year openingYear
  congr 1
  · exact Dawn.page_eq .main
  · exact Dawn.x_eq .main

theorem dawn_scale : dawn.hall.s = T.sZ :=
  T.sZ_reads.of_eq

theorem dawn_d : dawn.hall.d = mon 1 := by
  change K.of d = _
  exact ((T.mon_reads 1).congr (.of_forall (fun [_] => Real.rpow_one d))).of_eq

theorem dawn_lam : Price (2 * s 800) dawn.hall.lam := by
  have hm : dawn.hall.m = mon (s 800) := (T.mon_reads (s 800)).of_eq
  rw [Hall.lam, hm]
  zprice []

def lit (x : Point) : Prop :=
  dawn.hall.d ^ s 630 ≤ dawn.hall.level x

section

open T T.Glide
variable [Ridge] [Loop] [Early.Safe] [Backdrop] [Bridge.Dawn]

theorem fringe_lit {x : Point} (hx : x ∈ fringe) : lit x := by
  have lo {w a} (h : Pos w a) : Low w a := by
    intro bad
    have h' := bad.mul_price h.inv
    rw [add_neg_cancel, mul_inv_cancel₀ h.pos.ne'] at h'
    exact (show Low 0 (1 : K) by zprice []) h'
  have reg := Early.Safe.regular
  have cmp : dawn.hall.d ^ s 630 < 0.1 * (Early.annK.a * Early.annK.wide) := by
    have dn := (show Low 0 (0.1 : K) by zprice []).mul ((lo reg.a).mul (lo reg.wide))
    rw [dawn_d]
    refine (le_abs_self _).trans_lt ?_
    rw [← abs_of_pos (mul_pos (by karith : (0 : K) < 0.1) (mul_pos reg.a.pos reg.wide.pos))]
    exact High.abs_lt (by zprice []) dn
  by_contra! hn
  have lev := lt_of_not_ge hn
  have tiny := (Bridge.Dawn.sector.main (lev.trans cmp).le).1
  have hi : High 0 (sZ * mon (s 299) + sZ * K.real ridgeR) := by zprice []
  have lt := hi.abs_lt (show Low 0 (0.1 : K) by zprice [])
  rw [abs_of_pos (by karith : (0 : K) < 0.1)] at lt
  have pos : 0 < sZ * K.real ridgeR := by
    rw [ridgeR, map_div₀, map_one, map_ofNat]
    exact mul_pos (mon_pos _) (by karith)
  have h : |srad x - (3 + sZ * K.real ridgeR)| ≤ sZ * mon (s 299) := tiny.1
  apply (fringe_exterior hx).not_gt
  rw [abs_lt]
  constructor <;> karith [abs_le.mp h, pos, abs_lt.mp lt]

end

/-! ## Who plays at dawn

The inner ranks are not in the relay wallet. They can simply
be turned off in the chamber comparisons since their pads avoid
points with the ring clearance `lit`.
-/

variable [D.Geo.Widget] [Press] [T.Disk.Engine] [Inset]

abbrev start := morningPacket.docket .dawn
abbrev crisp := morningPacket.docket .crisp

theorem start_year : start.y = opening.y :=
  dawn_year

theorem start_top : start.top = openingYear.B0 :=
  congrArg Year.B0 start_year

theorem start_mem {s a} :
    a ∈ start.cells s ↔ s = .now ∧ a ∈ cells .main .full ∧
      a.rank ≤ 8 ∧ ¬ D.Geo.isLip a := by
  rw [start, selection_iff, Case.mem_cells]
  cases s <;> simp [morningPacket, Case.survey, Case.lower, Case.morning, Case.hasRank]

theorem start_trail : Trail start (Jetty.Taper dawn) := by
  intro v a ha e x
  obtain ⟨-, ha, hr, lip⟩ := start_mem.mp ha
  intro w light shine pos thin
  refine ⟨a, ha, rfl, hr, ?_, e, v, x, rfl, light, shine, pos, le_trans thin.le (by karith)⟩
  unfold D.Geo.row
  split_ifs with h h'
  · exact (lip (decide_eq_true ⟨Fin.ext h, h'⟩)).elim
  all_goals nofun

def solo (dw : ℝ) : Coupon :=
  ⟨dawn, dawn, false, dw⟩

open D.Scope

variable [Grain] [Peaks] [Loom] [Facia]

/-- Sector revenues for the broad dawn call. -/
structure Pass (dw : ℝ) : Prop where
  base : Certified start
  wallet : Wallet.Sealed (solo dw)
  inner {a} : sector .main a = .inner → a ∈ cells .main .full →
    ∀ v e x, lit x →
      (((dawn.lobby .full v).stave a).wing e).chart.pad x ≤ 0

namespace Pass

variable {dw : ℝ} (p : Pass dw)
include p
variable [Stave.Theory]

theorem off {s a} (ha : a ∈ start.cells s) (rank : a.rank < 3) (v e) {x} (hx : lit x) :
    ¬ D.Geo.Lamp ((start.stave s a v).wing e) x := by
  have rich := (p.base.ready.firm.soil (Cells.leaf ha)).stave () |>.rich (fun _ => v)
  refine mt (lamp_iff (rich.pen e).chart x).mp ?_
  obtain ⟨rfl, ha, -⟩ := start_mem.mp ha
  exact not_lt.mpr (p.inner (sector_inner.mpr rank) ha v e x hx)

theorem players {s a} (ha : a ∈ start.cells s) (v) :
    Listed (start.stave s a v) dawn 0 a.rank ∨
    (∀ e, Dark ((start.stave s a v).wing e) {x | lit x}) := by
  rcases lt_or_ge a.rank 3 with hr | hr
  · exact .inr fun e _ hx => p.off ha hr v e hx
  · obtain ⟨rfl, ha, -⟩ := start_mem.mp ha
    exact .inl (listed dawn rfl ha hr 0)

theorem dark {s a} (ha : a ∈ start.cells s) {U : Set Point}
    (high : ∀ x ∈ U, lit x) (ex : Wallet.expires dawn 0 a.rank U)
    (v e) : Dark ((start.stave s a v).wing e) U :=
  (p.players ha v).elim (fun h => h.dark ex e)
    (fun h => (h e).sub (fun x hx => high x hx))

variable [Pen.Press] [Pen.Chief] [CouponTheory]

theorem stable {U : Set Point} (high : ∀ x ∈ U, lit x)
    (wide : Avg.Wide start.top U)
    (secure : ∀ j, j ≤ 8 → Wallet.secure dawn 0 j U) (v) :
    start.Stable v U := by
  intro s a ha
  apply p.base.ready.secure ha wide
  intro e
  rcases p.players ha v with h | h
  · exact h.fenced (secure _ (start_mem.mp ha).2.2.1) e
  · exact ((h e).sub (fun x hx => high x hx)).fenced

theorem evict {s a} (ha : a ∈ start.cells s) {U : Set Point}
    (high : ∀ x ∈ U, lit x) (wide : Avg.Wide start.top U)
    (ex : Wallet.expires dawn 0 a.rank U) (v) :
    Expired (start.stave s a v) U :=
  p.base.ready.expired ha wide (p.dark ha high ex v)

open T T.Glide

theorem gone [AxK.Theory] [Ridge] [Loop] [Early.Safe] [Backdrop] [Bridge.Dawn] :
    Desolate start := by
  intro v s a ha
  apply p.evict ha (fun _ => fringe_lit) (fringe_top _)
  intro x hx alive
  have near := ((p.wallet.patrol 0).located alive).2
  apply (fringe_exterior hx).not_gt
  rw [abs_lt]
  constructor <;> karith [near.1, near.2]

end Pass

/-! ## In the chambers -/

variable [Beacon] [Beacon.Top]

namespace Pass

variable {dw : ℝ} (p : Pass dw)
include p

theorem roof : Wallet.Roof (solo dw) 0 bandOf.z :=
  p.wallet.roof 0 (Dawn.age _) (bandOf_isTop dawn_d dawn_scale)

theorem lofty : ∀ x ∈ loft bandOf, lit x :=
  fun _ hx => le_of_lt (p.roof.loft.high hx)

theorem height : Jetty.Height dawn (upper bandOf).region :=
  fun _ hx => p.roof.height hx

end Pass

omit [D.Geo.Widget] [Press] [T.Disk.Engine] [Inset] [Peaks] [Loom] [Facia]
  [Beacon] [Beacon.Top] in
theorem patch_eq : Wallet.patch dawn = pipe.rect 0.221 0.662 := by
  unfold Wallet.patch Banks.Pipe.rect
  unfold Hall.R
  rw [dawn_scale]
  rfl

theorem Pass.cap {dw} (p : Pass dw) :
    (upper bandOf).region ∩ pipe.rect 0.221 0.662 ⊆ (polar bandOf.p).region := by
  rw [← patch_eq]
  exact p.roof.patch_polar

namespace Pass

variable {dw} (p : Pass dw)
include p

theorem pilot [BandTheory] [Stave.Theory] {x} (hx : x ∈ Station.shell 0.34)
    (hz : 0.9 * bandOf.rho x ≤ bandOf.z x) :
    x ∈ face 9 ∧ x ∉ pipe.rect 0.221 0.662 ∧ DarkPoint start 0 x := by
  have hz' : 0.9 * Band.B ≤ bandOf.z x :=
    (mul_le_mul_of_nonneg_left (BandTheory.rho _ _).1 (by karith)).trans hz
  obtain ⟨hit, out⟩ := p.roof.sleeve (le_trans hx (by karith))
    (le_trans (by karith [(mon_pos _ : 0 < Band.B)]) hz')
  rw [← patch_eq]
  refine ⟨.inl hit, out, ?_⟩
  intro s a ha e
  rcases p.players ha 0 with listed | cold
  · exact fun lamp => p.roof.cold _ (start_mem.mp ha).2.2.1 hz' (listed.alive lamp)
  · exact cold e (p.roof.upper.high hit).le

/-- Compare with the sharper docket by erasing the cheaper ranks in the loft. -/
theorem agrees [Pen.Press] [Pen.Chief] [Stave.Theory] [CouponTheory]
    [AxK.Theory] [MantelTheory] [Forecast.Ready]
    (cert : Certified crisp) : Matched start crisp (loft bandOf) start.y.crewCut := by
  have width : T.sVal + s 267 ≤ start.top := by
    rw [start_top]
    dsimp [Year.B0, openingYear, Lane.startWt]
    price []
  have wide : Avg.Wide start.top (loft bandOf) :=
    fun _ hx => (disc_anti width).trans (loft_stable bandOf_ok seed_low hx)
  refine sharpen _ (j := 6) (.inl ⟨rfl, rfl, rfl⟩) p.base cert wide
    (p.stable p.lofty wide fun j _ => p.roof.loft.secure false j) ?_
  intro v s a ha rank
  exact p.evict ha p.lofty wide (p.roof.loft.expires false _ rank) v

end Pass

/-! ## Carrying the receipts -/

variable [Backdrop] [Pen.Press] [Pen.Chief] [Pairs.Registry]

/-- The program's receipts through the session. -/
class DawnPost [DawnProgram] : Prop where
  license : DawnLicense
  matinee [DawnStock] [KRespond] [Respond] [DawnShow] : Matinee
  pass : ∃ dw, Pass dw

class DawnSecured : Prop where
  secured : ∃ _p : DawnProgram, DawnPost

section
omit [Beacon.Top]

@[instance_reducible]
def appointment [DawnSecured] : DawnProgram :=
  DawnSecured.secured.choose

theorem receipts [DawnSecured] :
    letI := appointment
    DawnPost :=
  DawnSecured.secured.choose_spec

theorem grantDawn [DawnProgram] [DawnPost] : DawnLicense :=
  DawnPost.license

theorem grantMatinee [DawnProgram] [DawnPost] [DawnStock] [KRespond] [Respond] [DawnShow] :
    Matinee :=
  DawnPost.matinee
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.CapStage.appointment
  SmoothBranching.ADS.Ext.Room.CapStage.receipts
  SmoothBranching.ADS.Ext.Room.CapStage.grantDawn
  SmoothBranching.ADS.Ext.Room.CapStage.grantMatinee

end

abbrev Tray := Jetty.Purvey dawn (upper bandOf).region

section

variable [DawnProgram] [DawnStock] [KRespond]

abbrev Played :=
  DawnResult (start.office 0) pledge face (requests opening.N)
    dawnVenueK dawnS dawnMist

omit [Beacon.Top] [DawnProgram] [Peaks] [Facia] in
theorem assist (m : Matched start crisp (loft bandOf) start.y.crewCut)
    (play : Played) {x} (hx : x ∈ (polar bandOf.p).region) (v) :
    Price opening.goal
      ((crisp.office 0).eff (static dawnMist) (v, x) -
        (start.office 0).eff (static dawnMist) (v, x)) := by
  have h := play.standing
  have h' : (crisp.office 0).Standing (static dawnMist) := ⟨h.toFit, h.close⟩
  refine eff_eq_price rfl ?_
  rw [← neg_sub]
  have cut : opening.goal ≤ start.y.crewCut :=
    (through_crew opening_armed).trans_eq (congrArg Year.crewCut start_year.symm)
  have mem := upper_in_loft bandOf (polar_in_upper bandOf hx)
  exact ((m.same h h' mem v).mono cut).neg

variable [CouponTheory]

omit [Beacon.Top] [DawnProgram] [Peaks] [Facia] in
theorem awake (c : Certified start) (play : Played)
    {j} (hj : j ≤ 9) {x} (hx : x ∈ face j) (off : x ∉ pipe.ribbon opening.N)
    {U} (hx' : x ∈ U) (wide : Avg.Wide start.top U) (v)
    (ex : ∀ s, ∀ a ∈ start.cells s, Expired (start.stave s a v) U) :
    Price (claim j) (dawnS x) :=
  play.awake_of_cheap hj hx off ((c.cheap wide ex play.standing hx').mono <|
    ((claim_bound j).trans (through_crew opening_armed)).trans_eq
      (congrArg Year.crewCut start_year.symm))

theorem present [BandTheory] [Stave.Theory] [ArcTheory] {dw} (p : Pass dw)
    (tray : Tray)
    (m : Matched start crisp (loft bandOf) start.y.crewCut)
    (play : Played)
    (rights : pipe.ribbon opening.N ⊆ pipe.rect 0.221 0.662)
    (probe : DawnProgram.prog.arena.probe = requests)
    (res : DawnProgram.prog.reserve = pledge) :
    Matinee where
  probe := probe
  reserve := res
  showing := play
  assist := assist m play
  awake hj _ hx off _ hx' wide :=
    awake p.base play hj hx off hx' (by rw [start_top]; exact wide)
  enters := tray.face
  ribbon := rights
  band_probe := by
    rw [probe]
    exact band_probes _ _ _
  band x hx hz := by
    obtain ⟨admit, out, dark⟩ := p.pilot hx hz
    rw [← claim_nine]
    exact awake p.base play le_rfl admit (fun h => out (rights h))
      (show x ∈ disc start.top x by rw [mem_disc, sub_self]; exact .zero) (fun _ => disc_subset) 0
      (dark_disc p.base.ready dark)

end

variable [KeeperTheory] [Respond] [BackdropFit]
  [CouponTheory] [BandTheory] [Stave.Theory] [ArcTheory]

theorem admit_post {dw} (p : Pass dw)
    (tray : Tray)
    (m : Matched start crisp (loft bandOf) start.y.crewCut)
    (rights : pipe.ribbon opening.N ⊆ pipe.rect 0.221 0.662)
    {d : Banks.Dawn} {ψ}
    (terms : MatineeTerms (keeper start crisp ψ) (d.arena requests) pledge face) :
    DawnSecured := by
  let program : DawnProgram := ⟨d.arena requests, (keeper start crisp ψ).load, pledge⟩
  refine ⟨program, ⟨terms.booking, terms.reserved⟩, ?_, dw, p⟩
  intro _ _ _ _
  exact present p tray m (terms.earnings DawnShow.session) rights rfl rfl

abbrev morningHush := hush dawn.hall dawn.slip

open T T.Glide

variable [Keel] [Room.Reservation] [Forecast.Ready]
  [Crew.Theory] [Marshal.Theory] [Banks.Theory]
  [AxK.Theory] [MantelTheory] [SlideTheory] [TransferTheory]
  [Ridge] [Loop] [Early.Safe] [Bridge.Dawn] [Bridge.Outlook]

/-- Everything needed from dawn-era funds to pay for the dawn appointment. -/
theorem launch {dw} (p : Pass dw)
    (sharp : Certified crisp)
    (lamp : Relay.Lamp dawn.hall dawn.slip)
    (basePay : ∀ i, Fair start (calm morningHush i))
    (sharpPay : ∀ i, Fair crisp (allDay bandOf morningHush i))
    (pier : Wallet.PierSafe dawn Pairs.pier)
    (supply : Jetty.Height dawn (upper bandOf).region → Tray) :
    DawnSecured := by
  have tray := supply p.height
  obtain ⟨d, bank⟩ := tray.bank
  have plume : Plumb pipe Pairs.pier :=
    { sound := bank.pipe_ok
      radial := pier.s_eq.trans dawn_scale
      scale := rfl
      p_eq := pier.grains.1
      ep_eq := pier.grains.2
      standard := ⟨_, _, rfl, rfl⟩ }
  have wager := plume.wager bandOf morningHush bank Reservation.reserve
    Reservation.axes Reservation.uniform Reservation.late
  have cross : Crosses bandOf morningHush dawnGroundK.h pipe :=
    { ok := {
        polar_ok := polar_ok seed_low seed_small _
        upper_ok := upper_ok bandOf_ok seed_low seed_small.2 _
        hush_ok := lamp.ok le_rfl }
      pipe := bank.pipe_ok
      scale := rfl
      thick := ep_low.mono (by price [])
      swift := seed_low.mono (by price [])
      cap := p.cap
      clear := lamp.polar }
  have watches := cross.ok.watches (polar_view seed_small) (upper_view bandOf_ok seed_small.2)
  have counts : ∀ s, ∀ a ∈ start.cells s, s = .now ∧ a.rank ≤ 9 := by
    intro s a ha
    obtain ⟨hs, -, hr, -⟩ := start_mem.mp ha
    exact ⟨hs, hr.trans (by decide)⟩
  have book : Slots opening start :=
    ⟨opening_armed, dawn_year, slots_opening _ dawn_year (.inl rfl)⟩
  have book' : Slots opening crisp :=
    ⟨opening_armed, dawn_year, slots_opening _ dawn_year (.inr rfl)⟩
  have m := p.agrees sharp
  obtain ⟨ψ, terms⟩ := prepare_dawn bandOf_ok
    ⟨p.base, book, rfl, canPay_calm dawn_year basePay⟩
    ⟨sharp, book', rfl, canPay_allDay dawn_year sharpPay⟩
    dawn_lam (fun _ => rfl) counts m p.gone
    bank (fun _ => Or.inl) (burial bank _ Early.Safe.regular) start_trail cross watches wager
  exact admit_post p tray m ((Banks.at_pipe bank.pipe_ok).outer _ le_rfl) terms

end

open Ultra ZoomCalc Radial Crew Station Marshal Relay Ext.Stage Radial.Stage Silo Crown Zones AxK Ell

variable [Request] [Design] [Forecast]

/-! ## Starting the renewal

In the first compact step we compare two packet calls on the same
year: cutting down to the lower crop for Slate.
-/

section

variable [Zoom] [Pen.Press] [Pen.Chief] [CouponTheory]

/-- Crop after cutting down just the first docket. -/
theorem crop_left {D E : Docket} {U v}
    (r : D.Ready) (s : E.Ready) (peers : D.Peers E)
    (wide : Avg.Wide D.top U)
    (drop : D.Erasure 0 v U D.y.crewCut E.cells)
    (alike : ∀ k, ∀ a ∈ E.cells k, Alike (D.panel 0 v k a) (E.panel 0 v k a) U) :
    D.Bridges E 0 0 v v U D.y.crewCut := by
  have cut := r.sparse drop.sub
  have crop := cut.crop s (.zero _) (.zero _)
    ⟨⟨peers.year, peers.ifBoth, peers.lam⟩, wide, rfl, drop.stable, alike⟩
  exact (crop.symm.grow drop.sub (r.erase (.zero _) le_rfl wide drop)).symm

end

omit [Forecast] in
theorem outer_ramp [Block] [Zoom] {a : Hall K} (hd : 0 < a.d) {x}
    (hx : a.d ^ s 630 ≤ a.level x) : ramp a x = 1 :=
  ramp.outer hd (le_trans (mul_le_of_le_one_left (pow_pos hd _).le (by karith)) hx)

variable [Block] [Bell] [Aperture] [Vista] [T.Glide.Early]
  [D.Geo.Widget] [Press] [T.Disk.Engine] [Inset]

namespace Entry

/-- A single docket in Slate on the first ticket. The tank and
inner wall fields don't affect the panel comparison. -/
structure Setup where
  sun : K → Cloth K
  tank : K → Cloth K
  wall : K → Cloth K

variable (e : Setup)

def Setup.packet : Packet :=
  ⟨.one dawn, .one dawn, false, e.sun, e.tank, e.wall⟩

abbrev Setup.slate := e.packet.docket .slate

theorem mem {s a} :
    a ∈ e.slate.cells s ↔ s = .now ∧ a ∈ cells .main Case.slate.survey ∧
      (3 ≤ a.rank ∧ a.rank ≤ 8) ∧ ¬ D.Geo.isLip a := by
  rw [Setup.slate, selection_iff, Case.mem_cells]
  cases s <;> simp [Setup.packet, Case.hasRank]

variable [PiecerAll] [Head] [Harmony]

theorem select {s a} :
    a ∈ e.slate.cells s ↔ 3 ≤ a.rank ∧ a ∈ start.cells s := by
  rw [mem, start_mem]
  by_cases h : 3 ≤ a.rank
  · rw [mem_cells_relay (is_relay h), mem_cells_relay (is_relay h),
        Harmony.cells, Harmony.cells]
    simp only [h, true_and]
  · simp only [h, false_and, and_false]

variable [Grain] [Peaks] [Loom] [Facia]

abbrev floor := dawn.treat 0 8

omit [D.Geo.Widget] [Press] [T.Disk.Engine] [Inset] [PiecerAll] [Head] [Harmony]
  [Grain] [Peaks] [Loom] in
theorem floor_ten : floor ⊆ dawn.treat 0 10 :=
  fun _ hx => capped.mono hx (by norm_num)

variable {dw : ℝ} (p : Pass dw)
include p
omit [PiecerAll] [Head] [Harmony] in
theorem high : ∀ x ∈ floor, lit x :=
  fun _ hx => ((p.wallet.shore 0).treat (floor_ten hx)).1

variable [Rotate.GlassTheory] [Stave.Theory]
open Rotate

/-- Compare the relay panels on the renewal floor. These are
the two crops, not a literal edit: this uses the Facing from the
wallet for the staves themselves, and the band match derived
from that and chart legality, hence all glass. -/
theorem alike (ready : e.slate.Ready)
    {s a} (ha : a ∈ e.slate.cells s) (v) :
    Alike (start.panel 0 v s a) (e.slate.panel 0 v s a) floor := by
  have sa := ((select e).mp ha).2
  have sa' := start_mem.mp sa
  obtain ⟨rfl, here, ⟨lower, upper⟩, -⟩ := (mem e).mp ha
  have sector := is_relay lower
  have left := (mem_cells_relay sector).mp sa'.2.1
  have right := (mem_cells_relay sector).mp here
  have turn := p.wallet.turns v false (show (8:ℝ) ∈ Wallet.bids from ⟨by norm_num, by norm_num⟩)
    _ _ _ left right upper
  have leg := (p.base.ready.firm.soil (Cells.leaf sa)).stave () |>.rich (fun _ => v)
  have leg' := (ready.firm.soil (Cells.leaf ha)).stave () |>.rich (fun _ => v)
  have f : Passport.Facing (dawn.slip.year.pen a 20000) (dawn.slip.leaflet.ratio a)
      floor .ident false false
      (dawn.stave .full a v) (dawn.stave Case.slate.survey a v)
      (dawn.band .full a v) (dawn.band Case.slate.survey a v) := by
    have hl : dawn.hall.lane = .main := rfl
    simp only [Brochure.stave, Ticket.stave, Brochure.band, Ticket.band, hl, sector]
    exact turn
  refine ⟨rfl, ⟨.refl _ _, f.stave, ?_⟩, .zero _⟩
  exact BandMatch.glass
    (f.bandMatch (.refl _ _) (fun i => (leg.pen i).chart) (fun i => (leg'.pen i).chart))
    (fun _ hz => hz.2)

/-- Two changes on the floor: erase inner cells, compare relay crops. -/
theorem crop [Pen.Press] [Pen.Chief] [CouponTheory]
    (cert : Certified e.slate)
    (wide : Avg.Wide start.top floor) :
    Matched start e.slate floor start.y.crewCut := by
  have subcell : e.slate.cells ≤ start.cells :=
    fun _ _ ha => ((select e).mp ha).2
  have hd : 0 < dawn.hall.d := dawn_d.symm ▸ mon_pos _
  refine p.base.matched cert
    (fun _ => .one (fun _ _ => rfl) (fun _ hx => outer_ramp hd (high p _ hx))) ?_
  intro v
  have guard := (p.wallet.patrol 0).treat
    (show (8:ℝ) ∈ Wallet.bids from ⟨by norm_num, by norm_num⟩)
  have stable := p.stable (high p) wide (fun j hj => (guard j hj).secure false) v
  refine crop_left p.base.ready cert.ready ⟨rfl, fun _ _ => rfl, rfl⟩ wide
    ⟨subcell, (fun s a ha => stable s a (subcell s ha)), ?_⟩
    (fun _ _ ha => alike e p cert.ready ha v)
  intro s a ha skip
  have rank : a.rank < 3 := lt_of_not_ge (fun h => skip ((select e).mpr ⟨h, ha⟩))
  exact .inl (p.base.ready.expired ha wide fun i _ hx => p.off ha rank v i (high p _ hx))

end Entry

variable [Grain] [Loom] [Facia]

section

variable [Backdrop] [Pen.Press] [Pen.Chief] [Beacon] [Pairs.Registry]
  [DawnStock] [KRespond] [DawnProgram] [Matinee]

omit [Facia] in
theorem first_calls :
    calls dawn ⊆ DawnProgram.prog.arena.probe opening.N := by
  have ha : dawn.slip.age = 0 := Dawn.age _
  rw [calls, ite_eq_left ha, dawn_scale, Matinee.probe]
  exact fun _ h => .inl (.inl (lower_probes_polar _ _ h))

variable [Peaks] [DawnPost]

theorem first_floor : Entry.floor ⊆ face 9 ∧ Disjoint Entry.floor (pledge.ribbon opening.N) := by
  obtain ⟨dw, p⟩ := DawnPost.pass
  have shore := p.wallet.shore 0
  constructor
  · intro x hx
    obtain ⟨high, cost⟩ := shore.treat (Entry.floor_ten hx)
    refine Matinee.enters high (shore.off (Entry.floor_ten hx)) ?_
    have h := cost (35/2) (by norm_num)
    rw [map_div₀, map_ofNat, map_ofNat] at h
    exact h.trans (by karith)
  · rw [Set.disjoint_left]
    intro x hx hr
    have patch := Matinee.ribbon hr
    rw [← patch_eq] at patch
    exact Set.disjoint_left.mp shore.patch_treat (Entry.floor_ten hx) patch

end

open Stage.Scenario

variable [AlmanacTables] [RSky.Lamp] [Harbor.Morn] [Harbor.Shed]
variable [Backdrop] [DawnStock] [KRespond] [Script] [Cast]
variable [Warden.Archive] [NomNow] [NowTheory]
variable [Desk] [Desk.Compact] [Scenario] [Hand]

attribute [local instance] Scenario.calendar
open Calendar (slip)

section
omit [D.Geo.Widget] [Press] [T.Disk.Engine] [Inset] [Grain] [Loom] [Facia]

theorem first_office (hl : lane = .main) (ha : (slip 0).age = 0) :
    nowOffice = Office.one dawn := by
  rw [nowOffice_first ha, NowTheory.current_dawn ha hl]

theorem first_brochure (hl : lane = .main) (ha : (slip 0).age = 0) :
    singlePacket.now.lo = dawn :=
  congrArg Office.lo (first_office hl ha)

theorem packet_on_entry (hl : lane = .main) (ha : (slip 0).age = 0) :
    ∃ e : Entry.Setup, singlePacket = e.packet := by
  refine ⟨⟨singlePacket.sun, singlePacket.tank, singlePacket.wall⟩, ?_⟩
  unfold singlePacket Entry.Setup.packet
  rw [first_office hl ha]

end

variable [Pen.Press] [Pen.Chief] [Beacon] [Pairs.Registry] [Peaks]
  [DawnProgram] [DawnPost] [Matinee]
  [Respond] [BoxOffice]

section
variable [PiecerAll] [Head] [Harmony] [CouponTheory] [Rotate.GlassTheory] [Stave.Theory]
  [Pavilion] [KeeperTheory]

theorem trunk_first (hl : lane = .main) (ha : (slip 0).age = 0)
    (cert : Certified now)
    (wide : Avg.Wide now.top (singlePacket.now.lo.treat 0 8)) :
    Stationed (now.office 0) (singlePacket.now.lo.treat 0 8) 0.35
      (tankWidth (slip 0)) arrival (calls singlePacket.now.lo) twinMist := by
  obtain ⟨dw, p⟩ := DawnPost.pass
  have b := first_brochure hl ha
  have year : renewal.y = start.y := congrArg (fun t : Brochure => t.slip.year) b
  have hy := year.trans dawn_year
  have lam : start.lam = now.lam :=
    (congrArg (fun t : Brochure => t.hall.lam) b).symm
  rw [b] at wide ⊢
  have m : Matched start now Entry.floor start.y.crewCut := by
    obtain ⟨e, he⟩ := packet_on_entry hl ha
    rw [now, he] at cert wide ⊢
    exact Entry.crop e p cert wide
  have played := Matinee.showing
  rw [← Matinee.probe] at played
  refine first_year played (BoxOffice.premiere hl ha) hy rfl rfl lam
    (dawn_lam.mono (by price [])) first_floor.1 first_floor.2 first_calls ?_
  intro x hx v
  exact ⟨_, _, _, hx, crew_gain _, (arrival_cut _).trans_eq (congrArg Year.crewCut year), m v⟩

end

/-! Through the lower chamber at this entry, carrying especially
the fixed **output** probes of the dawn arena. -/

variable [DawnLicense] [DawnShow]
  [AxK.Theory] [MantelTheory] [Zones.SlideTheory]

theorem cue_first (hl : lane = .main) (ha : (slip 0).age = 0)
    {D E : Docket}
    (sharp : Posting E renewal twinMist (fun _ => calls singlePacket.now.lo))
    (m : Matched D E (floorCap bandOf.p) D.y.crewCut) :
    Cue D (singlePacket.now.lo.treat 0) (calls singlePacket.now.lo) := by
  have early := Calendar.today.early (by rw [ha]; decide)
  have b := first_brochure hl ha
  have watches : Watches (calls dawn) ground film.twin := by
    have t := BoxOffice.premiere hl ha
    rw [t.ground_eq, t.film_eq]
    have sub : DawnProgram.prog.arena.probe opening.N ⊆ DawnProgram.prog.arena.probe 0 := by
      rw [Matinee.probe]
      exact WD_anti _ _ (Nat.zero_le _)
    have w := DawnLicense.toBooking.watches
    exact {
      source := fun a h => DawnShow.session.source.watches a (first_calls h)
      gauge := fun a h => w.gauge a (sub (first_calls h))
      venue := fun a h => w.venue a (sub (first_calls h))
    }
  rw [b] at sharp ⊢
  have age : dawn.slip.age = 0 := Dawn.age _
  rw [calls, ite_eq_left age, dawn_scale] at sharp watches ⊢
  obtain ⟨dw, p⟩ := DawnPost.pass
  refine lower_cue bandOf_ok early ?_ ?_ watches sharp ?_ m
  · exact lower_ok seed_low seed_small (p.wallet.lower 0 age) _
  · intro x hx
    have c : x ∈ Wallet.cap 0.385 0.615 := ⟨hx.1, hx.2.1⟩
    have off := (p.wallet.cap 0 (by norm_num) (by norm_num)).off c
    have h : x ∈ dawn.treat 0 7.2 := (p.wallet.shore 0).renewal
      (show (7.2:ℝ) ∈ Wallet.bids by norm_num [Wallet.bids])
      ⟨hx.2.2, off.trans (by karith)⟩
    exact capped.mono h (by norm_num)
  · have x : (slip 0).x = Lane.main.startWt :=
      (congrArg (fun t : Brochure => t.slip.x) b).trans (Dawn.x_eq _)
    change _ ≤ if _ then _ else _
    rw [ite_eq_left ha, x]
    dsimp [Band.cost, Lane.startWt]
    price []

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStage
