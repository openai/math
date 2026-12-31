module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Erase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Outlook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.BankPersey
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStageContracts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetTithe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomPalaceStep
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Horizon
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStage.Shelter

/-!
# Renewal at the aperture

Instantiate the two-moment eraser after the matinee at dawn
(ADS `rell`).

* Solve in `ice`, a crisp configuration streamlined for polar
  weather. It activates P; we commit a *marker* as well as a
  metric on each trial. The reservation ensures initial agreement
  (including with the preliminarily booked correction), and
  provides a fresh answer to each two-moment request.
* We need equation accuracy up to a footprint score. For recovery
  here, the apertures are clear and off the polar tips. For
  archiving away from the crossing, there's a colder refuge on
  which we can compare back to the matinee suite of layers by
  erasure.
* Exit to the full pole configuration by another edit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Activation

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open Ultra ZoomCalc Cal
open scoped Matrix

open Silo Station Radial Crew Marshal
variable [Request] [Design] [Forecast] [Block]

local notation "polarFee" => 4 * openingYear.cheap 9
local notation "boost" => (s 350 : ℝ)
local notation "request" => 300 * openingYear.farPay
local notation "poleWidth" => 2 * opening.first

/-- Prices from the morning dial. -/
structure Rates : Prop where
  pos : 0 < (s 301 : ℝ)
  fine : 1000 * (s 301 : ℝ) ≤ s 302
  widen : (s 275 : ℝ) ≤ s 302
  big : 1e20 * (s 302 : ℝ) ≤ s 330
  gain : 1e20 * (s 330 : ℝ) ≤ boost
  spin : 1e40 * boost ≤ T.sVal
  metric : T.sVal ≤ 2 * T.hVal
  wide : 1e20 * T.sVal ≤ poleWidth
  fee_room : 1e20 * poleWidth ≤ polarFee
  cheap : polarFee ≤ openingYear.farPay
  arm : 100 * poleWidth ≤ CapStage.entry ∧ CapStage.entry ≤ polarFee
  call : poleWidth ≤ openingYear.crewWidth ∧ openingYear.crewRadius ≤ CapStage.entry
  region : 3 * T.sVal ≤ openingYear.x * c 99.9 ∧ openingYear.x * c 99.9 ≤ openingYear.B0
  reach : request ≤ opening.goal ∧ request ≤ openingYear.crewCut
  jump : boost ≤ 8 * opening.gain
  win : 1e20 * boost ≤ openingYear.crewWin

theorem rates : Rates := by
  have hx : 1e21 * T.sVal ≤ openingYear.x := by
    dsimp only [openingYear, Stage.Lane.startWt]
    eprice []
  constructor
  all_goals
    try dsimp only [opening, Dial.dawn, CapStage.entry, Year.cheap, Year.p, Dial.gain]
    try rw [show (9 : Year.Rank).val = 9 from rfl]
    try apply And.intro
  all_goals eprice [hx]

variable [Bell]

theorem day : (Dawn.slip .main).year = openingYear := by
  have h : ∀ y z : Year, y.menu = z.menu → y.x = z.x → y = z := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl rfl
    rfl
  exact h _ _ (Dawn.page_eq _) (Dawn.x_eq _)

variable [Aperture] [Vista] [T.Glide.Early]

theorem s_eq : dawn.hall.s = T.sZ := T.sZ_reads.of_eq

variable [Backdrop]

omit [Aperture] [Bell] [T.Glide.Early] in
theorem a_eq : dawnGroundK.a = T.Magnitude.base.spin :=
  T.Atlas.spin_reads.of_eq

open Relay Relay.Wallet Pairs
variable [Grain] [Peaks] [Facia] [Keel] [Loom] [Rider]
  [D.Geo.Widget] [Press] [T.Disk.Engine] [Inset]
  [MorningBank] [Meridian]

-- Keep a common bank context for private lemmas.

set_option linter.unusedSectionVars false

local instance : Desk := Dawn.desk .main
local instance : AlmanacTables := AlmanacTables.dummy
local instance : Calendar := Dawn.calendar .main

abbrev pair := (morningPacket.ensemble .ice 0).coupon

theorem purse : morningPacket.Purse .ice 0 ⟨dawnVenueK, dawnHallK⟩ (fun _ _ => True) :=
  MorningBank.purse rfl

theorem birth : Birth ⟨dawnVenueK, dawnHallK⟩ dawn where
  age := (purse.lease.1 rfl).age
  nom _ := rfl
  graze _ := rfl
  venue := MorningBank.agrees

theorem sealed : Wallet.Sealed pair :=
  Meridian.sealed purse.province purse.cash.ensemble

theorem safe : PierSafe dawn pier :=
  Meridian.pier purse.province purse.cash.ensemble.y birth

theorem s_pier : pier.s = T.sZ := safe.s_eq.trans s_eq

open CapStage AxK

/-! ## The cap for polar erasures -/

abbrev portico := Wallet.cap 0.385 0.625

theorem region : pier.lines.region = portico := safe.region

theorem portico_contains : pier.slab ⊆ portico := region ▸ safe.line.region

theorem guarded (v) : Wallet.Harbor pair v portico :=
  sealed.cap v (by constructor <;> norm_num) (by constructor <;> norm_num)

theorem near {x} (hx : x ∈ portico) : |srad x - 3| ≤ 0.40 := by
  have h := hx.1 0.4 (by norm_num)
  norm_num [map_div₀, map_ofNat] at h ⊢
  exact h

variable [AxK.Theory]

theorem portico_wide : Avg.Wide 0 portico :=
  fun _ hx => polarAt_disk (σ := T.sZ) (StdPos.real Grain.pos).low hx

theorem grains : pier.p ≤ 1e-4 ∧ pier.ep ≤ 1e-4 := by
  have a : Grain.p ≤ 1e-4 := Grain.tiny.trans (by norm_num)
  have b : Grain.ep ≤ Grain.p := by
    refine mul_le_of_le_one_left Grain.pos.le ?_
    exact Real.sqrt_le_one.mpr (a.trans (by norm_num))
  rw [safe.grains.1, safe.grains.2,
    show (1e-4 : K) = K.real 1e-4 by norm_num [map_div₀, map_ofNat]]
  exact ⟨K.real_strictMono.monotone a, K.real_strictMono.monotone (b.trans a)⟩

/-! ## Launch conditions for the solver -/

variable [Beacon] [Registry] [Pen.Press] [Pen.Chief]
  [DawnStock] [Ell.KRespond] [DawnProgram] [Matinee]
  [T.Bridge.Outlook]

abbrev ice := morningPacket.docket .ice
abbrev crisp := morningPacket.docket .crisp
abbrev pole := morningPacket.docket .pole

abbrev sortie : Port :=
  ⟨pier, s 301, T.sVal, s 330, boost, poleWidth, polarFee, openingYear.farPay,
    dawnGroundK.a, ice.lam, dawnVenueK, dawnMist⟩

theorem dawn_probes : pier.lines.probes ⊆ requests opening.N := by
  intro a ha
  refine .inl (.inl ⟨ha.1, ?_, ?_⟩)
  · exact show (a 0).2 ∈ portico from region ▸ ha.2.1
  · intro t ht
    have h := (ha.2.2 t ht).1
    have hw : (s 275 : ℝ) ≤ pier.T := safe.T_eq.symm ▸ rates.widen
    refine ⟨h.1.mono hw, ?_⟩
    change High (s 275 : ℝ) (Zones.stride T.sZ _ _)
    rw [← s_pier]
    exact h.2.mono hw

theorem warm : Warm poleWidth pier.lines.probes dawnMist :=
  warm_weaken Matinee.showing.warm le_rfl dawn_probes

theorem launch : sortie.Ready where
  A_pos := rates.pos
  T_room := show _ ≤ pier.T from safe.T_eq.symm ▸ rates.fine
  G_room := show 1e20 * pier.T ≤ _ from safe.T_eq.symm ▸ rates.big
  boost_room := rates.gain
  spin_room := rates.spin
  W_room := rates.wide
  H_room := rates.fee_room
  cap_room := rates.cheap
  p_lo := ⟨_, Grain.pos, safe.grains.1.ge⟩
  ep_lo := ⟨_, Grain.ep_pos, safe.grains.2.ge⟩
  p_hi := grains.1
  ep_hi := grains.2
  s_pos := show 0 < pier.s from s_pier.symm ▸ mon_pos _
  s_price := show ExactPrice T.sVal pier.s from s_pier.symm ▸ .mon _
  δ_pos := show 0 < pier.δ from safe.delta.symm ▸ mon_pos _
  δ_price := show ExactPrice (s 301) pier.δ from safe.delta.symm ▸ .mon _
  hall := safe.hall
  depth := safe.depth
  line := safe.line
  a := by
    change Price T.sVal dawnGroundK.a
    rw [a_eq]
    change Price _ (K.real √3 * mon T.sVal / 2)
    zprice []
  cosmo := purse.license.valid.lam
  anchor_symm _ := ((T.Bridge.Outlook.view .main).firm.wholes _).symm
  anchor_time x t := ((T.Bridge.Outlook.view .main).firm.toric rfl x).time t
  anchor_lifts := (T.Bridge.Outlook.view .main).firm.width.lifts
  anchor_hol {x} hx := by
    refine (T.Bridge.Outlook.view .main).range.crisp 0 le_rfl (by simpa using T.sVal_pos.le) ?_
    have q : K.real Grain.p ∈ Set.Ioc (0 : K) 0.1 :=
      ⟨(StdPos.real Grain.pos).pos, safe.grains.1.ge.trans <| grains.1.trans (by norm_num)⟩
    exact axis_gap ((by norm_num : (2 : K) ≤ 2.1).trans (polar_axis q (portico_contains hx)))
  anchor {x} hx y hy := by
    have k := near (portico_wide _ (portico_contains hx) hy)
    change Price T.sVal (dawnVenueK y - KerrK.bl dawnGroundK.a y)
    rw [a_eq]
    exact ((T.Bridge.Outlook.view .main).range.close (k.trans (by norm_num))).mono
      (by simpa using rates.metric)
  seed := ⟨warm.symm, fun x => (warm.toric x).time, warm.lifts, warm.watches⟩
  seed_hol := warm.hol
  seed_gap := Matinee.showing.close.mono rates.arm.1

/-! ## Invoices brought by the matinee -/

variable {x : KV 4}

theorem lee17 (hx : x ∈ pier.hall 17) : x ∈ lee dawn 0 8 17 :=
  have hh : x ∈ pier.slab ∩ lee dawn 0 8 17 := by
    rwa [safe.public_lee 0 (by constructor <;> norm_num)]
  hh.2

theorem sees (hx : x ∈ pier.hall 17) : (dawn.atlas 0).through 8 x ≤ 17.5 := by
  have t := (lee17 hx).2 17.5 (by norm_num)
  norm_num [map_div₀, map_ofNat] at t ⊢
  exact t

theorem not_tip (hx : x ∈ pier.hall 17) : x ∉ tip pier :=
  fun k => (by norm_num : ¬ (19 : K) ≤ 17.5) ((safe.tip 0 _ k).trans (sees hx))

theorem patch_pledge : pledge.ribbon opening.N ⊆ Wallet.patch dawn := by
  intro x hx
  have k := Matinee.ribbon hx
  refine ⟨?_, k.2⟩
  change |(srad x - 3) / dawn.hall.s - _| ≤ _
  rw [s_eq]
  exact k.1

theorem invoice (hx : x ∈ pier.hall 17) {p} (hp : p ≤ request)
    (pay : x ∈ pledge.ribbon opening.N → p ≤ polarFee + 8 * opening.gain) :
    Price p (earlier (static dawnMist) x + vault x) := by
  have hv := portico_contains hx.1
  have hh := Matinee.enters (lee17 hx).1
    (((guarded 0).off hv).trans (by norm_num)) (sees hx)
  have k := launch.slab_radius hx.1
  have hr : x ∈ shell 0.36 := abs_le.mpr (by constructor <;> linarith [k.1, k.2])
  have e := hp.trans rates.reach.1
  have a := Matinee.showing.earns 9 le_rfl x hh hr p (by rwa [claim_nine]) pay 0
  have b := (Matinee.assist hv 0).mono e
  have h := b.add a
  rw [← add_assoc, sub_add_cancel] at h
  exact h

theorem breakthrough (hx : x ∈ pier.hall 17) :
    Price (polarFee + boost) (earlier (static dawnMist) x + vault x) := by
  refine invoice hx ?_ (fun _ => add_le_add le_rfl rates.jump)
  change sortie.H + sortie.boost ≤ 300 * sortie.cap
  linarith only [launch.cap_room, launch.H_room, launch.W_room, launch.spin_room, launch.boost_pos]

theorem reserve_cold (hx : x ∈ pier.hall 17 ∩ pier.cold 0.39) :
    Price request (earlier (static dawnMist) x) := by
  have off : x ∉ pledge.ribbon opening.N :=
    fun k => Set.disjoint_left.mp safe.patch_warm hx (patch_pledge k)
  have h := invoice hx.1 le_rfl (fun k => (off k).elim)
  rwa [show vault x = 0 from Matinee.showing.off x off, add_zero] at h

/-! ## Standing, including low orders -/

variable [ArcTheory]
variable {g : Field4}

theorem regular (h : sortie.Fit g) : Regular poleWidth pier.lines.probes g :=
  ⟨⟨h.lifts, h.hol⟩, h.arcs⟩

theorem near_anchor (h : sortie.Fit g) : Price entry (g - dawnVenueK) :=
  (h.gap.mono rates.arm.2).sub_trans Matinee.showing.close

theorem sound (h : sortie.Fit g) (x) :
    Price 0 (g x) ∧ (g x).det < 0 ∧ ExactPrice 0 (g x).det := by
  have k (y : KMat 4 4) (hy : y ∈ disc 0 (dawnMist x)) : Price 0 y := by
    change High _ _ at hy
    simpa only [sub_add_cancel] using hy.price.add (warm.bound x)
  have hx : High 0 (g x - dawnMist x) := (h.gap x).high launch.H_pos
  have l : High 0 ((g x).det - (dawnMist x).det) := by
    have det (y) (hy : y ∈ disc 0 (dawnMist x)) : Price 0 (Matrix.det y) := by
      simpa only [mul_zero] using (k y hy).detZ
    simpa only [add_zero, sub_zero] using Hol.id.detZ.high_sub_disc det hx (by simp) hx
  refine ⟨k _ hx, ?_⟩
  zprice +sign [warm.det_neg x, warm.det_price x, l]

theorem first_order (h : sortie.Fit g) : Price 0 (EE.Spot.dm g) := by
  intro x i j k
  have a := ((regular h).hol x).entryZ j k
  have b := (warm.hol x).entryZ j k
  have t := (a.sub b).price_difZ_disc (p := sortie.H) (fun y _ => h.gap y j k)
    mem_disc_self (Gnomon.price_single i)
  rw [(a.at_disc mem_disc_self).difZ_sub (b.at_disc mem_disc_self)] at t
  have t' : Price 0 (EE.Spot.dm g x i j k - EE.Spot.dm dawnMist x i j k) :=
    t.mono (show 0 ≤ sortie.H + 0 - sortie.W by
      linarith only [launch.H_room, launch.W_pos])
  simpa only [sub_add_cancel] using t'.add (warm.dm_bound x i j k)

/-- Docket paying for the solver's trials. No wall patching. -/
structure Capsule (d : Docket) : Prop where
  year : d.y = openingYear
  pivot : d.pivot = static dawnVenueK
  full (x : _) : d.alpha x = 1
  bedside : d.Bedside
  ready : d.Ready

theorem capIce : Capsule ice :=
  ⟨day, rfl, fun _ => rfl, purse.license.bedside, purse.license.ready⟩

theorem capCrisp : Capsule crisp :=
  let c := MorningBank.purse (k := .crisp) rfl
  ⟨day, rfl, fun _ => rfl, c.license.bedside, c.license.ready⟩

theorem capPole : Capsule pole :=
  let c := MorningBank.purse (k := .pole) rfl
  ⟨day, rfl, fun _ => rfl, c.license.bedside, c.license.ready⟩

namespace Capsule

variable {d : Docket} (c : Capsule d)
include c

theorem budget : request ≤ d.y.crewCut := c.year.symm ▸ rates.reach.2

theorem standing (h : sortie.Fit g) (i) : (d.office i).Standing (static g) where
  width :=
    (regular h).toUniformZ.pre_snd.mono' (show _ ≤ d.y.crewWidth by rw [c.year]; exact rates.call.1)
  symm x := h.symm x.2
  bound x := (sound h _).1
  det_neg x := (sound h _).2.1
  det_price x := (sound h _).2.2
  close := by
    change Price d.y.crewRadius (_ - d.pivot)
    rw [c.year, c.pivot]
    exact fun x => ((near_anchor h).mono rates.call.2) x.2

theorem patch (g) : d.patch g = g := funext fun x => Docket.patch_eq (c.full x) _

theorem trusted (h : sortie.Fit g) : d.Trusted (static g) := by
  simpa only [c.patch] using c.bedside.patch (c.standing h 0)

theorem eff (i g) : (d.office i).eff g = d.estate i g := by
  rw [Docket.eff_eq, Docket.load, c.patch, add_sub_cancel]

theorem edit [CouponTheory]
    {d' i i' g' U cs v}
    (c' : Capsule d') (hi : d.Charged i) (hi' : d'.Charged i')
    (h : sortie.Fit g) (h' : sortie.Fit g') (eq : Set.EqOn g g' U)
    (ed : d.Edit d' i i' v v U request cs) (hx : x ∈ U) :
    Price request ((d.office i).eff (static g) (v, x) - (d'.office i').eff (static g') (v, x)) := by
  rw [c.eff, c'.eff]
  have k := c.ready.edit c'.ready hi.toUsable hi'.toUsable c.budget ed
  have a := k.compare (c.trusted h) (c'.trusted h')
  have t := ((a.congr eq (request + d.y.crewTax)).estate x hx)
  rw [add_sub_cancel_right, min_self] at t
  exact t

theorem lifts [Marshal.Theory] {i} (hi : d.Charged i) (h : sortie.Fit g) :
    Lifts ((d.office i).eff (static g)) := by
  rw [c.eff]
  have k := c.trusted h
  exact ((c.ready.paid hi k).width c.ready.toValid.band_top hi.toUsable.thin k.width).estate.lifts

end Capsule

/-! ## Weather and prices -/

open Rotate (Iso)

abbrev Marker := ↥Pairs.can

/-- Active effective equation on static input. Take spectator 0:
the answer is independent of spectator and stationary in time as well,
see `through_time`. -/
abbrev debt (i : Marker) (g : Field4) := answer i (static g)

variable [Marshal.Theory] [Room.Reservation]

theorem stamp (i : Marker) : Warranty i := Room.Reservation.warranty i.property

theorem paid (i : Marker) (h : sortie.Fit g) : ice.Paid i (static g) :=
  capIce.ready.paid (stamp i).ice.charged (capIce.trusted h)

theorem through_time (i : Marker) (h : sortie.Fit g) (v t) :
    (ice.office i).eff (static g) (v, shiftT t x) = debt i g x := by
  have pos (x) : (Iso.az t 0).pos x = shiftT t x := by
    rw [Iso.pos_az, K.cos_zero, K.sin_zero]
    simp only [zero_mul, one_mul, sub_zero, zero_add]
    funext j; fin_cases j <;> rfl
  have aligned : ice.Aligned i 0 v (Iso.az t 0) := by
    right
    constructor
    · have f := purse.license.kicker.echo 0 v t 0 ⟨fun _ => trivial, fun _ => rfl⟩
      rwa [zero_add] at f
    · intro s a _ l e n z y
      rw [Bool.xor_false, pos]
      exact (stamp i).shift ..
  have turn := (paid i h).aligned aligned (by
    intro y _
    rw [pos, Iso.m_az, Iso.azMat_zero, Matrix.transpose_one, one_mul, mul_one]
    exact h.time ..)
  change _ = (ice.office i).eff (static g) (0, x)
  rw [capIce.eff, ← pos, turn.estate, Iso.m_az, Iso.azMat_zero, Matrix.transpose_one,
    one_mul, mul_one]

theorem read_ice (i : Marker) (h : sortie.Fit g) (v) :
    (ice.office i).eff (static g) (v, x) = debt i g x := by
  simpa only [shiftT_zero] using through_time (x := x) i h v 0

theorem ice_windy : ice.Windy pier.lines.weather :=
  (purse.funds.use (.venue (j := .porch) (z := 0) trivial (by intro he; cases he))).2.1

theorem registers (i : Marker) (h : sortie.Fit g) : Weft pier (debt i g) where
  symm y := by
    rw [← read_ice i h 0, capIce.eff]
    exact (paid i h).symm _
  time _ t := through_time i h 0 t
  lifts :=
    (capIce.lifts (stamp i).ice.charged h).comp
      (.pair (.const 0) .id) (Set.mapsTo_univ ..)
  arcs a ha :=
    ((paid i h).breeze ice_windy (stamp i).ice.worn h.arcs |>.estate _ ha).congr
      (fun t _ => by
        rw [← capIce.eff]
        exact read_ice i h (a t).1)

theorem cap_pos : 0 < openingYear.farPay := launch.H_pos.trans_le launch.cap_room

theorem cap_boost : 1e20 * boost ≤ openingYear.farPay := by
  change 1e20 * sortie.boost ≤ sortie.cap
  linarith only [launch.spin_room, launch.W_room, launch.H_room, launch.cap_room, launch.boost_pos]

theorem stable (i : Marker) {g' p} (h : sortie.Fit g) (h' : sortie.Fit g')
    (hp : p ≤ 225 * sortie.cap) (hg : Price p (g' - g)) :
    Price (p + sortie.G)
      ((debt i g' - sortie.vacuum g') - (debt i g - sortie.vacuum g)) := by
  have eq (g) : debt i g - sortie.vacuum g = slice (ice.load i (static g)) 0 := by
    change slice ((ice.office i).eff (static g)) 0 - _ = _
    rw [capIce.eff]
    rfl
  rw [eq, eq]
  refine ((paid i h').lip (capIce.trusted h) 0 p hg).mono (le_min ?_ ?_)
  · apply le_trans _ capIce.budget
    change _ ≤ 300 * sortie.cap
    linarith only [show 1e20 * sortie.boost ≤ sortie.cap from cap_boost, hp,
      launch.boost_room, launch.boost_pos]
  · rw [capIce.year]
    refine add_le_add le_rfl (le_trans ?_ rates.win)
    change _ ≤ 1e20 * sortie.boost
    linarith only [launch.boost_room, launch.boost_pos]

/-! ## Geometry certificates for the calls -/

open Crown (Stand)
open D.Scope (Dark Fenced)

variable {a : Year.Cell} {f : Stand}

def Present (a : Year.Cell) : Prop := a ∈ Silo.cells .main .full ∧ ¬ D.Geo.isLip a

theorem in_morning {k : Case} (full : k.survey = .full) :
    a ∈ (morningPacket.docket k).cells f ↔ f = .now ∧ Present a ∧ k.hasRank a.rank := by
  cases f with
  | ahead =>
    change a ∈ (∅ : Finset _) ↔ _
    simp
  | now =>
    change a ∈ k.cells ↔ _
    rw [Case.mem_cells, full, and_iff_right rfl]
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

theorem in_ice :
    a ∈ ice.cells f ↔ f = .now ∧ Present a ∧ 6 ≤ a.rank ∧ a.rank ≤ 9 := by
  rw [ice, in_morning rfl]; simp [Case.hasRank]

theorem in_crisp :
    a ∈ crisp.cells f ↔ f = .now ∧ Present a ∧ 6 ≤ a.rank ∧ a.rank ≤ 8 := by
  rw [crisp, in_morning rfl]; simp [Case.hasRank]

theorem in_pole :
    a ∈ pole.cells f ↔ f = .now ∧ Present a ∧ a.rank ≤ 9 := by
  rw [pole, in_morning rfl]; simp [Case.hasRank]

theorem crisp_ice : crisp.cells ≤ ice.cells := by
  intro f _ ha
  obtain ⟨rfl, hp, lo, hi⟩ := in_crisp.mp ha
  exact in_ice.mpr ⟨rfl, hp, lo, hi.trans (by decide)⟩

theorem ice_pole : ice.cells ≤ pole.cells := by
  intro f _ ha
  obtain ⟨rfl, hp, _, hi⟩ := in_ice.mp ha
  exact in_pole.mpr ⟨rfl, hp, hi⟩

structure RelayCell (a : Year.Cell) : Prop where
  member : a ∈ Press.cells .full
  staves (v) : dawn.stave .full a v = Wallet.stave dawn v .full a

theorem relay_cell (hp : Present a) (h : ¬ a.rank.val < 3) : RelayCell a := by
  have he : sector .main a = .relay := by simp [sector, h]
  constructor
  · exact (mem_cells_relay he).mp hp.1
  · intro v
    have e : sector dawn.hall.lane a = .relay := he
    rw [Brochure.stave, Ticket.stave, e]
    rfl

theorem ice_relay (ha : a ∈ ice.cells f) : RelayCell a :=
  let ⟨_, hp, lo, _⟩ := in_ice.mp ha
  relay_cell hp (not_lt.mpr (le_trans (by decide : 3 ≤ 6) lo))

variable {U : Set (KV 4)} {v : K}

theorem RelayCell.fenced (r : RelayCell a) (h : secure dawn v a.rank U) (e) :
    Fenced ((dawn.stave .full a v).wing e) U := by
  rw [r.staves]
  exact fun _ _ m => h ⟨_, _, r.member, rfl, _, m⟩

theorem RelayCell.dark (r : RelayCell a) (h : expires dawn v a.rank U) (e) :
    Dark ((dawn.stave .full a v).wing e) U := by
  rw [r.staves]
  exact fun _ k m => h k ⟨_, _, r.member, rfl, .inr ⟨_, m⟩⟩

theorem RelayCell.smooth (r : RelayCell a) (h : Wallet.clear dawn v a.rank U) (e) :
    Marshal.Smooth ((dawn.stave .full a v).wing e) U := by
  rw [r.staves]
  exact fun y d c p t k => h k ⟨_, _, r.member, rfl, _, y, d, c, p, t, rfl⟩

/-! ## Recovery in the hall -/

theorem hall_wide (b) : Avg.Wide ice.top (pier.hall b) := by
  have h : sortie.A + sortie.spin ≤ 3 * T.sVal := by
    change _ ≤ 3 * sortie.spin
    linarith only [launch.spin_pos, launch.A_le_T, launch.T_le_spin]
  have t : sortie.A + sortie.spin ≤ ice.y.B0 := by
    rw [capIce.year]
    exact (h.trans rates.region.1).trans rates.region.2
  exact fun x hx _ hy => launch.hall_near hx (launch.disc_cart _ x (disc_anti t hy))

variable [CouponTheory] [Stave.Theory]

theorem clean : Pairs.Clear := by
  intro y hy f a ha
  cases (in_ice.mp ha).1
  exact capIce.ready.clean ha (hall_wide _) ((ice_relay ha).smooth (safe.cleared _ _)) hy

theorem free (i : Marker) (hx : x ∈ pier.hall 17) :
    (ice.office i).FreeAt 0 x request := by
  refine capIce.ready.free capIce.bedside (stamp i).ice.charged capIce.budget ?_ (fun _ _ => rfl)
  intro f a ha
  left
  intro y hy
  have h := hall_wide 17 _ hx hy
  exact (stamp i).ice.pale _ _ _ ha y (not_tip h) (clean y h f a ha) _ _

theorem recover (i : Marker) (h : sortie.Fit g) {p b} (hb : b ≤ 17)
    (hp : p ≤ 225 * sortie.cap)
    (eq : ∀ y ∈ pier.hall b, Price p (debt i g y))
    (hx : x ∈ pier.hall b) :
    Price (p + 1e20 * boost) (EE.Spot.divDen g (debt i g) x) := by
  have k := free i (Pier.hall_mono hb hx)
  refine (k (p := p) (capIce.standing h i) (fun y hy => eq y (hall_wide b _ hx hy))).mono
    (le_min ?_ (add_le_add le_rfl ?_))
  · change p ≤ 225 * openingYear.farPay at hp
    linarith only [hp, cap_boost, cap_pos]
  · change _ ≤ ice.y.crewWin
    rw [capIce.year]
    exact rates.win

/-! ## No outstanding debt on the cold side

In a slightly larger refuge we may edit back to the matinee
configuration and price there. In particular, rank 9 expires
completely.
-/

theorem cold_edit (i : Marker) (wide : Avg.Wide ice.top U)
    (fence : ∀ j, secure dawn 0 j U)
    (expire : expires dawn 0 9 U) :
    ice.Edit crisp i 0 0 0 U request crisp.cells where
  peers := ⟨rfl, fun _ _ => rfl, rfl⟩
  wide := wide
  left := crisp_ice
  right := le_rfl
  stable f a ha := by
    have h := crisp_ice f ha
    cases (in_ice.mp h).1
    exact capIce.ready.secure h wide ((ice_relay h).fenced (fence _))
  identical f a ha := by
    obtain ⟨rfl, _, _, hi⟩ := in_crisp.mp ha
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    by_contra k
    exact (by decide : ¬ (9 : Year.Rank) ≤ 8) (((stamp i).rank k).2.1 ▸ hi)
  erase f a ha notIn := by
    obtain ⟨rfl, hp, lo, hi⟩ := in_ice.mp ha
    have k : ¬ a.rank ≤ 8 :=
      fun h => notIn (in_crisp.mpr ⟨rfl, hp, lo, h⟩)
    have j : a.rank = 9 := by
      change a.rank.val ≤ 9 at hi
      change ¬ a.rank.val ≤ 8 at k
      exact Fin.ext (by change _ = 9; omega)
    exact .inl (capIce.ready.expired ha wide ((ice_relay ha).dark (j.symm ▸ expire)))
  erase' _ _ ha k := (k ha).elim

theorem initial : sortie.Fit sortie.seed where
  toWeft := launch.seed
  hol := launch.seed_hol
  gap := by rw [sub_self]; exact Price.zero
  broad _ := by rw [sub_self]; exact Hol.const _

theorem cold_paid (i : Marker) (h : sortie.Fit g) {c u}
    (support : Function.support (g - sortie.seed) ⊆ pier.behind c)
    (lt : u < c) (hu : u ∈ Set.Icc 0.33 0.39)
    (hx : x ∈ pier.hall 17 ∩ pier.cold u) :
    Price request (debt i g x) := by
  obtain ⟨pad, sec, exp⟩ := safe.refuge_safe 0
    (show (17 : ℝ) ∈ Set.Icc 16 17 by constructor <;> norm_num) hu
  let V := refuge dawn pier 0 17 u
  have hx' : x ∈ V := ⟨lee17 hx.1, .inr hx.2⟩
  have ht : dawn.slip.x * SmoothBranching.ADS.c 99.9 ≤ ice.top := by
    change ice.y.x * _ ≤ ice.y.B0
    rw [capIce.year]
    exact rates.region.2
  have edit := cold_edit i (D.Scope.Room.mono pad ht) sec exp
  have eq : Set.EqOn g sortie.seed V := by
    intro y hy
    by_contra k
    have b : y ∈ pier.behind c := support (sub_ne_zero.mpr k)
    rcases hy.2 with r | r
    · exact r b.1
    · exact Pier.cold_not_behind r lt b
  have p : Price request (debt i g x - earlier (static dawnMist) x) :=
    capIce.edit capCrisp (stamp i).ice.charged (.zero _) h initial eq edit hx'
  simpa only [sub_add_cancel] using p.add (reserve_cold ⟨hx.1, Pier.cold_mono hu.2 hx.2⟩)

/-! ## Call for the two moments -/

theorem prepared : ∃ i, sortie.Prepared (debt i sortie.seed) := by
  obtain ⟨marker, ok, bound, adjust⟩ :=
    Room.Reservation.init clean (capIce.standing initial 0)
  let i : Marker := ⟨marker, ok⟩
  let F := debt i sortie.seed
  let O := earlier (static sortie.seed)
  let D := F - O - vault
  have booked := Room.Reservation.reserve
  have old : Lifts O :=
    (capCrisp.lifts (.zero _) initial).comp
      (.pair (.const 0) .id) (Set.mapsTo_univ ..)
  have lifts : Lifts D :=
    ((registers i initial).lifts.sub old).sub booked.lifts
  have gain y (hy : y ∈ pier.hall 17) : Price (sortie.H + sortie.boost) (F y - D y) := by
    rw [show F y - D y = O y + vault y by simp [D]; abel]
    exact breakthrough hy
  refine ⟨i, ?_, D, lifts, gain, ?_⟩
  · intro y hy
    have a := (gain y hy).mono (le_add_of_nonneg_right launch.boost_pos.le)
    have b : Price sortie.H (D y) := (bound y hy).sub (booked.price y)
    simpa only [sub_add_cancel] using a.add b
  · intro ρ w b z hz
    have k : z ∈ Pairs.disk pier :=
      le_trans hz (pow_le_pow_left₀ w.lo w.hi _)
    exact ⟨adjust b z k (w.cover b z hz) 0 (by decide), adjust b z k (w.cover b z hz) 1 le_rfl⟩

theorem authority : sortie.Authority debt where
  start := prepared
  reg i _ := registers i
  recovery i _ _ _ h _ hb hp eq _ := recover i h hb hp eq
  exterior i _ _ _ h support hu lt _ hc _ :=
    cold_paid i h support lt ⟨hu, lt.le.trans hc⟩
  update i _ p ρ h hp _ w ask := by
    let post (b) : Offer pier p boost := {
      ρ
      inc := (ask b).M
      slope := (ask b).N
      radius := ⟨w.lo, w.hi⟩
      base := (ask b).total
      top := (ask b).first
      approx := (ask b).compatible }
    obtain ⟨j, hj, bill, reply⟩ :=
      Room.Reservation.step clean (capIce.standing h 0) i.property hp post w.cover
    exact ⟨⟨j, hj⟩, bill, reply⟩
  stability i _ _ _ := stable i

/-! ## Return to pole configuration -/

theorem wide_exit : Avg.Wide pole.top portico := by
  have h : 0 ≤ openingYear.B0 :=
    (le_trans (by positivity [T.sVal_pos]) rates.region.1).trans rates.region.2
  rw [← capPole.year] at h
  exact D.Scope.Room.mono portico_wide h

theorem exit_expired (ha : a ∈ pole.cells f) (low : a.rank < 8) (v) :
    Expired (pole.stave f a v) portico := by
  obtain ⟨rfl, hp, _⟩ := in_pole.mp ha
  by_cases h : a.rank.val < 3
  · obtain ⟨_, rich, _⟩ := (capPole.ready.snap v ha).footing
    have sec : sector .main a = .inner := by simp [sector, h]
    intro e z b lit hx
    let w := (pole.stave .now a v).wing e
    have k : High 0 (w.chart.pad (w.hit z b) - 1) :=
      (rich.pen e).canvas_pad (lt_of_lt_of_le (by norm_num) lit.illum.canvas) z
    have t : w.chart.pad (w.hit z b) ≤ 0 :=
      MorningBank.inner sec hp.1 v e _ ((guarded v).high hx).le
    linarith [(abs_lt.mp (StdPos.one.exceeds k)).1]
  · exact capPole.ready.expired ha wide_exit
      ((relay_cell hp h).dark ((guarded v).expires false _ low))

theorem exit_edit (i : Ink) (v) :
    pole.Edit ice i i v v portico request ice.cells where
  peers := ⟨rfl, fun _ _ => rfl, rfl⟩
  wide := wide_exit
  left := ice_pole
  right := le_rfl
  stable f a ha := by
    have h := ice_pole f ha
    have sec : secure dawn v a.rank portico :=
      fun _ _ m k => (guarded v).secure false _ m k (.inl birth.age)
    cases (in_ice.mp ha).1
    exact capPole.ready.secure h wide_exit ((ice_relay ha).fenced sec)
  identical f a ha := by
    cases (in_ice.mp ha).1
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  erase f a ha notIn := by
    obtain ⟨rfl, hp, hi⟩ := in_pole.mp ha
    have low : a.rank < 6 := lt_of_not_ge (fun k => notIn (in_ice.mpr ⟨rfl, hp, k, hi⟩))
    exact .inl (exit_expired ha (low.trans (by decide)) v)
  erase' _ _ ha k := (k ha).elim

theorem crest (i : Marker) (h : sortie.Bridge g (debt i g)) :
    Crest i g where
  can := i.property
  standing := capPole.standing h.toFit i
  regular := regular h.toFit
  time := h.time
  dm_bound := first_order h.toFit
  close := near_anchor h.toFit
  gap := h.gap
  support := h.support
  broad := h.broad
  arms := h.arms
  equation v y hy := by
    have d := capPole.edit capIce (stamp i).pole.charged (stamp i).ice.charged
      h.toFit h.toFit (fun _ _ => rfl) (exit_edit _ v) (portico_contains hy.1)
    rw [read_ice i h.toFit] at d
    have price : payday ≤ request := by unfold payday; linarith only [cap_pos]
    simpa only [sub_add_cancel] using (d.mono price).add (h.equation _ hy)

public theorem renew [EraseTheory] : Polar where
  crest := by
    obtain ⟨i, g, h⟩ := EraseTheory.solve launch authority
    exact ⟨i, g, crest i h⟩

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Polaris.Activation.renew

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Activation
