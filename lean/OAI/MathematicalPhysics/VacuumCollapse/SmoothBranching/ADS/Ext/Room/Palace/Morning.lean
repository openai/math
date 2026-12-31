module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace.Festival
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace.Etiquette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStageContracts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Dawn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.RangePalette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.OpeningPilot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.PalaceWelcome
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsCove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloDaylight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Startup earnings and entry into renewal

ADS `rell`, `rattach`. Here:

* Premiere: achieving effective prices;
* Overture: gauges and leading edges;
* Doorstep: credentialing the startup offer in a step.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace.Morning

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
# Premiere: Earnings of the polarized startup call

Putting together the station and polar solver. This pays **effective**
prices before attempting comparison on either renewal zone.

* `Bill`, `Revenue`: Earnings of the polar booth (full call except
  for the lip). Through the lower rates we can erase the steering
  packets by price. At high rates either we get a quiet comparison
  or we enter the polar chamber. Horizontally we compare earnings
  to the station (including through-rung prices); vertical earnings
  here take full advantage of the activation solving the equation
  in the polar chamber. And not just the field equation: we must
  promote these to earnings for a suitable choice of plate.
* `Matins`: concrete ingredients to pay these bills; station and
  polar guarantees and credentials for the calls.
* `target`: earn even when using the ordinary year's convention
  rather than synthetic calls; the lip comes back.
* `heard`: compare now with solo solvers on either renewal zone
  (provided we pass regularity, boundary and gauge tests). Payment works even
  for optics and a little beyond the zone we will keep. See ADS
  `rell`, `rattach`.
-/

section

section
open Ultra ZoomCalc Stage Relay Silo Radial Crew Marshal Station
open CapStage Polaris Pairs
variable [Request] [Design] [Forecast] [Block] [Bell]

/-- Opening currency. -/
abbrev Y := Dawn.slip .main

theorem year : Y.year = openingYear := by
  have u {m n x y p q} (e : m = n) (h : x = y) : Year.mk m x p = Year.mk n y q := by cases e; cases h; rfl
  exact u (Dawn.page_eq _) (Dawn.x_eq _)

abbrev rung := Station.stop Y.year
abbrev highPay : ℝ := 20 * Y.year.farPay

theorem rung_pay (j) : rung j ≤ highPay := by
  dsimp only [rung,highPay]; eprice [Y.year.pos,j.isLt]

theorem pay_goal : highPay ≤ claim 9 := by
  rw [claim_nine]
  change _ ≤ Station.summit openingYear
  rw [← year]
  eprice [Y.year.pos]

theorem pay_cut : highPay ≤ Y.year.crewCut := by
  eprice [Y.year.pos]

theorem rung_claim {j} (hj : j ≤ 8) : rung j ≤ claim j := by
  rw [claim,ite_eq_right (hj.trans_lt (by decide)).ne,← year]

theorem gap_rung {j} (hj : j ≤ 8) :
    rung j ≤ 0.99 * Y.year.cheap 9 ∧
    rung j + Y.year.crewTax ≤ Pairs.fee ∧
    rung j ≤ Pairs.fee := by
  have e : j.val < (9 : Year.Rank).val := hj.trans_lt (by decide)
  rw [Pairs.fee, ← year]
  have h : rung j ≤ 0.99 * Y.year.cheap 9 := by eprice [Y.year.pos,e]
  refine ⟨h,?_,h.trans (by eprice [Y.year.pos])⟩
  have tax : Y.year.crewTax ≤ Y.year.cheap 9 := by eprice [Y.year.pos]
  have pos : 0 < Y.year.cheap 9 := by eprice [Y.year.pos]
  linarith only [h,tax,pos]

variable [Aperture] [Vista] [T.Glide.Early] [D.Geo.Widget] [Press] [T.Disk.Engine]
variable [Inset] [Backdrop] [DawnStock] [Ell.KRespond]
variable [Pen.Press] [Pen.Chief]

abbrev width : ℝ := Y.x * c 87

def grey := act morningPacket .dawn 0 (Crew.static dawnMist)

def gold (g : Cloth K) (i : Ink) := act morningPacket .pole i (Crew.static g)

abbrev lights (g : Cloth K) (i : Ink) :=
  Lantern.dawn dawnHallK grey.movie (gold g i).movie

abbrev suite (g : Cloth K) (i : Ink) := Lantern.suite (lights g i)

variable {g : Cloth K} {i : Ink} {v : K} {x : KV 4}

/-- Where density payments are due. -/
structure Due (x : KV 4) : Prop where
  enters : dawnHallK.off x ≤ 0.8
  shell : x ∈ Station.shell 0.36

structure Revenue (g : Cloth K) (i : Ink) (p : ℝ) (v : K) (x : KV 4) : Prop where
  lamp (k) : ExactPrice 0 k →
    Price p (lights g i v (x,k) - (gold g i).light v (x,k))
  paid : Due x → Lantern.Paid p ((gold g i).movie v) (lights g i v) x

omit [Backdrop] [DawnStock] [Ell.KRespond] [Pen.Press] [Pen.Chief] in
theorem gold_open : (gold g i).Open v x :=
  ⟨0, fun _ _ => rfl⟩

omit [Pen.Press] [Pen.Chief] in
theorem grey_open : grey.Open v x :=
  ⟨0, fun _ _ => rfl⟩

theorem Revenue.eff [Crew.Theory] {p} (h : Revenue g i p v x) (d : Due x) :
    Price p ((gold g i).eff (v,x)) := by
  rw [gold_open.eff]
  intro k l
  have t := ((h.paid d).eff k l).re
  change Price _ (((_ : K) : KC)).re at t
  simpa using t

variable [Keel] [Loom] [Grain]

structure Bill (g : Cloth K) (i : Ink) : Prop where
  house : House dawn pier
  ambient : grey.Eligible width
  fresh : (gold g i).Eligible width
  shutter : Shutter.Grey width (Shutter.polar dawnHallK)
  ink : Warranty i
  gap : Price Pairs.fee (g - dawnMist)
  support : Function.support (g - dawnMist) ⊆ pier.behind 0.35
  equation (v : K) (x : KV 4) : x ∈ pier.hall 16 → Price highPay ((gold g i).eff (v,x))

open EE.Spot Raw

namespace Bill
variable (b : Bill g i)
include b

theorem by_match [Crew.Theory] {p}
    (m : Lantern.Match p ((gold g i).movie v) (grey.movie v) x)
    (earn : Due x → Price p (grey.eff (v,x))) : Revenue g i p v x where
  lamp k hk := Wash.swap_price' b.shutter (fun _ => m.lamp k hk)
  paid d := Lantern.dawn_match b.shutter m (grey_open.earn (earn d))

theorem hall [Crew.Theory] (mem : x ∈ pier.hall 16) :
    Revenue g i highPay v x := by
  have a : Lantern.Paid highPay ((gold g i).movie v) (lights g i v) x :=
    Lantern.dawn_on (b.house.polar_on mem.1) (gold_open.earn (b.equation _ _ mem))
  exact ⟨a.goal,fun _ => a⟩

variable [Marshal.Theory] [Warden.LowTheory] [Foyer.FrameTheory] [Plate.ShellTheory]
variable [Stave.Theory] [CouponTheory] [ListOK]

theorem horizontal {q p : ℝ} (le : q ≤ highPay) {U}
    (box : Box dawn v U)
    (buy : QuietBox dawn v U ∨ q ≤ 0.99 * Y.year.cheap 9)
    (pos : 0 < p) (qp : q + Y.year.crewTax ≤ p)
    (bed : PriceOn U p (g - dawnMist))
    (mem : x ∈ U) :
    Lantern.Match q ((gold g i).movie v) (grey.movie v) x := by
  have k : ShortPair (gold g i) grey v U q :=
    pole_dawn rfl b.fresh.ready b.fresh.charged.toUsable
      (fun _ _ ne => by_contra fun n => ne (b.ink.rank n).2.1) box buy _ _
  have tax : 0 ≤ Y.year.crewTax := by eprice [Y.year.pos]
  exact (k.link b.fresh b.ambient (le.trans pay_cut)).matchesHere b.fresh b.ambient pos le_rfl
    ((le_add_of_nonneg_right tax).trans qp) (le_sub_iff_add_le.mpr qp) bed mem

variable [Crew.Theory] [Registry] [Beacon] [DawnProgram] [Matinee]

theorem economy [Reservation] {j} (r : Economy dawn v x j) :
    Revenue g i (rung j) v x := by
  obtain ⟨budget,hgap,fee⟩ := gap_rung r.low
  have p : 0 < Pairs.fee := (stop_pos _ _).trans_le fee
  refine b.by_match (b.horizontal (rung_pay j) Box.univ (.inr budget) p hgap
    (fun y _ => b.gap y) (Set.mem_univ _)) (fun d => ?_)
  have e : x ∈ CapStage.face j := .inr ⟨d.enters,
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) dawn.slip.scale.Ldiam_pos.le).trans
      ((bar_pos _).le.trans r.bottom),.inl r.through⟩
  have h := Matinee.showing.earns _ (r.low.trans (by decide)) _ e d.shell _
    (rung_claim r.low)
    (fun _ => fee.trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) opening.gain_pos.le))) v
  change Price _ (grey.eff (v,x) + vault x) at h
  simpa only [add_sub_cancel_right] using h.sub ((Reservation.reserve.price x).mono fee)

theorem royal (r : Royal dawn v x) :
    Revenue g i highPay v x := by
  by_cases h : x ∈ pier.slab
  · exact b.hall (b.house.hall r h)
  obtain ⟨out,U,mem,box,free⟩ := b.house.row r h
  have p : 0 < highPay + Y.year.crewTax := add_pos
    (by eprice [Y.year.pos]) (by eprice [Y.year.pos])
  refine b.by_match (b.horizontal le_rfl box.toBox (.inl box) p le_rfl ?_ mem) ?_
  · intro y hy
    have z : (g - dawnMist) y = 0 := by_contra fun n => Set.disjoint_left.mp free hy (b.support n)
    rw [z]
    exact Price.zero
  · intro d
    have e : x ∈ CapStage.face 9 := .inr ⟨d.enters,
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) dawn.slip.scale.Ldiam_pos.le).trans
        ((bar_pos _).le.trans (b.house.bottom r)),b.house.summit r⟩
    have s : dawn.hall.s = T.sZ := T.sZ_reads.of_eq
    unfold Wallet.patch Hall.R at out
    rw [s] at out
    exact (Matinee.showing.earns_off le_rfl e d.shell
      (fun k => out (Matinee.ribbon k)) v).mono pay_goal

end Bill

end

/-! ## Practicing at startup -/

section
open Ultra ZoomCalc Stage Relay Silo Radial Crew Marshal Station
open CapStage Polaris Pairs

theorem restore [Warden.LowTheory] [Zoom] {g g' : KMat 4 4} (h : Wholesome 1e-6 g)
    (s : g'.IsSymm) (c : High 0 (g' - g)) : Wholesome 1e-7 g' := by
  apply h.stable s
  have t := (ExactPrice.real (by norm_num : (1e-100 : ℝ) ≠ 0)).low
  norm_num [map_div₀,map_ofNat] at t
  intro i j
  have k : High 0 (g' i j - g i j) := c.entry i j
  exact (k.abs_lt t).le.trans (by norm_num)

theorem health [Warden.LowTheory] [Zoom] {g : KMat 4 4} (h : Wholesome 1e-7 g) : Healthy g := by
  apply h.healthy (by norm_num)
  have t := (ExactPrice.real (by norm_num : (1e-7 : ℝ) ≠ 0)).low
  norm_num [map_div₀,map_ofNat] at t ⊢
  exact t

variable [Request] [Design] [Forecast] [Block] [Bell]

abbrev finalWidth := Y.x * c 90

theorem width_pos : 0 < width := by eprice [Y.year.pos]

theorem warm_width : 2 * opening.first ≤ width := by
  change 2 * (openingYear.x * c 72) ≤ _
  rw [← year]
  eprice [Y.year.pos]

theorem static_width {g : Cloth K} (h : UniformZ (2 * opening.first) g) :
    UniformZ width (Crew.static g) :=
  (h.mono' warm_width).comp UniformZ.id.snd (fun _ _ hx => High.snd hx)

theorem ticket_fee :
    10 * (width + Y.year.x / Y.year.menu.v 244.75) ≤ finalWidth := by
  eprice [Y.year.pos]

theorem scale_width : T.sVal ≤ width := by
  rw [width,Y,Dawn.x_eq,Lane.startWt]
  eprice []

theorem polar_width : s 420 ≤ width := by
  rw [width,Y,Dawn.x_eq,Lane.startWt]
  eprice []

theorem price_le_entry : Y.f * (Y.page.v 234.2 : ℝ) ≤ CapStage.entry := by
  rw [CapStage.entry,← year]
  eprice [Y.year.pos]

omit [Bell] in
theorem entry_pos : 0 < CapStage.entry := by eprice [openingYear.pos]

variable [Aperture] [Vista] [T.Glide.Early] [D.Geo.Widget] [Press] [T.Disk.Engine]
variable [Inset] [Backdrop] [DawnStock] [Ell.KRespond] [Pen.Press] [Pen.Chief]
variable [Keel] [Loom] [Grain]

/-- Practical ingredients from the polar chamber and licenses. -/
structure Matins (g : Cloth K) (i : Ink) : Prop where
  house : House dawn pier
  d : 0 < dawnHallK.d
  s : dawnHallK.s ≤ 1
  venue (x) : Wholesome 1e-6 (dawnVenueK x)
  fake : ∀ x, 0.38 ≤ |AxK.srad x - 3| → dawnMist x = dawnVenueK x
  grant {k : Case} : k.morning → morningPacket.License k (fun _ _ => True)

  ink : Warranty i
  stand : (gold g i).office.Standing (gold g i).g
  wide : UniformZ (2 * opening.first) g
  time : ∀ x t, g (AxK.shiftT t x) = g x
  close : Price CapStage.entry (g - dawnVenueK)
  gap : Price Pairs.fee (g - dawnMist)
  support : Function.support (g - dawnMist) ⊆ pier.behind 0.35
  equation (v x) : x ∈ pier.hall 16 → Price highPay ((gold g i).eff (v,x))

namespace Matins

variable {g : Cloth K} {i : Ink} (m : Matins g i)
include m

theorem wholesome [Warden.LowTheory] (x) : Wholesome 1e-7 (g x) :=
  restore (m.venue x) (m.stand.symm (0,x)) ((m.close x).high entry_pos)

variable [Warden.LowTheory] [Registry] [Beacon] [DawnProgram] [Matinee] [ElemTheory]

theorem bill : Bill g i where
  house := m.house
  ambient := {
    ready := (m.grant rfl).ready
    bedside := (m.grant rfl).bedside
    charged := .zero _
    standing := Matinee.showing.standing
    healthy x :=
      grey_open.patched ▸ health (restore (m.venue _)
        (Matinee.showing.standing.symm x) ((Matinee.showing.close _).high entry_pos))
    pos := width_pos
    band := ⟨by change 10000 * (Y.x * c 71) ≤ width; eprice [Y.year.pos],
      by change width ≤ Y.year.B0; eprice [Y.year.pos]⟩
    thin := .zero _ _
    width := (show grey.patched = grey.g from morningPacket.patch_morning .dawn rfl _) ▸
      static_width Matinee.showing.warm.toUniformZ }
  fresh := {
    ready := (m.grant rfl).ready
    bedside := (m.grant rfl).bedside
    charged := m.ink.pole.charged
    standing := m.stand
    healthy x := gold_open.patched ▸ health (m.wholesome x.2)
    pos := width_pos
    band := ⟨by change 10000 * (Y.x * c 85) ≤ width; eprice [Y.year.pos],
      by change width ≤ Y.year.B0; eprice [Y.year.pos]⟩
    thin := fun s a h l e n z =>
      (m.ink.pole.thin s a h l e n z).mono' polar_width
    width := (show (gold g i).patched = _ from morningPacket.patch_morning .pole rfl _) ▸
      static_width m.wide }
  shutter := Shutter.grey_polar width_pos.le m.house.s_pos m.s (by
    rw [show dawnHallK.s = T.sZ from T.sZ_reads.of_eq]
    exact (ExactPrice.mon _).low.mono scale_width)
  ink := m.ink
  gap := m.gap
  support := m.support
  equation := m.equation

section
omit [Warden.LowTheory] [ElemTheory]

theorem grey_rotary [AxK.Theory] : grey.Rotary (Set.range rotate) := by
  constructor
  · apply (m.grant rfl).kicker.rotary
    rintro _ ⟨z,rfl⟩ v
    exact .inl ⟨0,z,⟨fun _ => trivial,nofun⟩,rfl,(add_zero _).symm⟩
  · rintro _ ⟨z,rfl⟩ x
    change dawnMist ((AxK.rotM z).mulVec x.2 + Pi.single 0 0) = _
    rw [AxK.rotM_mulVec,Pi.single_zero,add_zero]
    exact (Matinee.showing.warm.toric x.2).axial z

theorem grey_time (u t : K) : grey.Rotary {Palace.shift u t} := by
  constructor
  · apply (m.grant rfl).kicker.rotary
    rintro _ rfl
    exact Packet.Beats.time rfl (fun _ _ => trivial)
  · rintro _ rfl x
    simpa [grey,act,Crew.static,Turn.act,Palace.shift,Wash.shift_eq] using
      (Matinee.showing.warm.toric x.2).time t

omit [Registry] [Beacon] [DawnProgram] [Matinee]

theorem gold_time (u t : K) : (gold g i).Rotary {Palace.shift u t} := by
  constructor
  · refine (m.grant rfl).kicker.rotary_ink ?_ nofun ?_
    · rintro _ rfl
      exact Packet.Beats.time rfl (fun _ _ => trivial)
    · rintro _ rfl v s a _ l b n z x
      simpa [pose,Palace.shift,Rotate.Iso.pos,Wash.shift_eq] using!
        m.ink.shift v (v+u) s a l b n z x t
  · rintro _ rfl x
    simpa [gold,act,Crew.static,Turn.act,Palace.shift,Wash.shift_eq] using m.time x.2 t

end

variable [AxK.Theory]

omit [Warden.LowTheory] [ElemTheory] [Registry] [Beacon] [DawnProgram] [Matinee] in
theorem gross :
    Warden.Gross (Y.x * c 89) dawnHallK Y.time dawnVenueK (5 - Y.X⁻¹) (fun _ => g) where
  width := (static_width m.wide).mono' (by eprice [Y.year.pos])
  symm _ _ := m.stand.symm (0,_)
  fake _ x hx := by
    have hi : 0.38 ≤ AxK.srad x - 3 := by
      change _ ≤ AxK.srad x at hx
      linarith only [hx,tiny Y (Dawn.normal _).X]
    rw [← m.fake x (hi.trans (le_abs_self _))]
    by_contra h
    have k := (m.house.safe.slab (m.support (show (g - dawnMist) x ≠ 0 from
      sub_ne_zero.mpr h)).1).1.2
    have le : AxK.srad x - 3 ≤ 0.17 * dawnHallK.s := (div_le_iff₀ m.house.s_pos).mp k
    linarith only [le,m.s,hi]
  time _ _ x := m.time x _
  axial h _ x := Wash.axial_trivial (ite_eq_left rfl) _ _ h

variable [Marshal.Theory] [Foyer.FrameTheory] [Plate.ShellTheory]

theorem stock : Lantern.DawnStock finalWidth dawnHallK Y grey.movie (gold g i).movie where
  ambient := m.bill.ambient.clear.ready ticket_fee (ite_eq_left rfl) (fun _ _ _ =>
    m.bill.ambient.hours (m.grey_time ..) rfl)
  fresh := m.bill.fresh.clear.ready ticket_fee (ite_eq_left rfl) (fun _ _ _ =>
    m.bill.fresh.hours (m.gold_time ..) rfl)
  axialD _ _ := m.bill.ambient.clear.axial (m.bill.ambient.axial m.grey_rotary
    (fun _ => ⟨_,rfl⟩) _)
  shade := .of_polar (ite_eq_left rfl) (m.bill.shutter.mono (by eprice [Y.year.pos]))

  line := line Y (Dawn.normal _).X
  s_pos := m.house.s_pos
  tight := by
    rw [Plate.tight,ite_eq_left (show dawnHallK.lane = .main from rfl)]
    exact pow_nonneg m.d.le _

omit [Warden.LowTheory] [ElemTheory] [Marshal.Theory] [Foyer.FrameTheory] [Plate.ShellTheory]

omit [Registry] [Beacon] [DawnProgram] [Matinee] [AxK.Theory] in
theorem small {x} (lo : dawnHallK.R x < 0.088) : g x = dawnMist x := by
  by_contra h
  exact lo.not_ge (le_trans (by norm_num)
    (m.house.safe.slab (m.support (show (g - dawnMist) x ≠ 0 from sub_ne_zero.mpr h)).1).1.1)

open scoped Matrix

theorem axis {x} (low : dawnHallK.level x ≤ 3 * Y.dial.Ldiam) (θ) :
    g (AxK.rot θ x) = AxK.rotM θ * g x * (AxK.rotM θ)ᵀ := by
  have room := m.house.toGlobe.indoor (low.trans (mul_le_mul_of_nonneg_right (by norm_num)
    Y.scale.Ldiam_pos.le))
  have lo : dawnHallK.R x < 0.088 := lt_of_not_ge fun e => room.not_ge (m.house.depth _ e).le
  rw [m.small lo,m.small ((Wash.R_rot ..).trans_lt lo)]
  exact (Matinee.showing.warm.toric x).axial θ

end Matins

/-! ## Actual startup convention -/

abbrev bundle (g : Cloth K) (i : Ink) : Bundle := plain morningPacket i (static g)

namespace Bill
variable {g : Cloth K} {i : Ink} (b : Bill g i)
variable [ListOK]
include b

theorem occupancy : (gold g i).d.occupied .now := by
  obtain ⟨_,c,_,_,h,_⟩ := b.house.safe.vega
  have r : Relays ⟨9,c⟩ := h
  exact ⟨⟨9,c⟩,pole_cells.mpr ⟨r.atMain _,r.noLip⟩⟩

theorem prepared [D.E.Size] [D.G.Maker] : (bundle g i).Ready false := by
  have t := b.fresh.trusted
  rw [show (gold g i).patched = (gold g i).g from morningPacket.patch_morning .pole rfl _] at t
  exact
    { slow := Finset.Subset.refl _
      fast := Finset.empty_subset _
      empty := nofun
      lambda := b.fresh.ready.lam
      healthy v x := (gold_open.patched ▸ b.fresh.healthy (v,x) : Healthy ((gold g i).g (v,x)))
      width := t.width
      coat := fun _ h => b.ink.clasp.ready _ h 0
      now := fun _ v x => t.close .now b.occupancy (v,x)
      ahead := fun h => (Finset.not_nonempty_empty h).elim
      warm := nofun }

theorem noms (v) : UniformZ Y.year.B0 (dawn.nom v) :=
  Sweep.slice_uniform (b.fresh.ready.nom .now b.occupancy) v

variable [Stave.Theory] [CouponTheory]

theorem tandem (v) : Tandem (bundle g i) (gold g i) v (balcony dawn) :=
  plain_tandem rfl b.fresh.ready b.fresh.charged.toUsable b.house.toGlobe.mat _

variable [D.E.Size] [D.G.Maker] [D.G.Office] [Foyer.Seal] [Foyer.LinenTheory]

theorem tab {e y} (t : Foyer.Annual dawn e y) (v) :
    Tandem.Accounts (bundle g i) (gold g i).d.cells v (balcony dawn) :=
  let f : (bundle g i).Form id dawn dawn := ⟨.inl rfl,rfl,rfl,fun _ => rfl,fun _ => rfl⟩
  single_accounts b.prepared f rfl rfl rfl t (b.tandem v).sub (mapped f b.noms b.noms)

end Bill

variable [D.E.Size] [D.G.Maker]

abbrev target (g : Cloth K) (i : Ink) (v : K) (x : KV 4) (p : ℝ) :=
  ((bundle g i).prize v).Fits dawnHallK (dawnHallK.coneWidth Y.X (-0.02)) p (suite g i v) x

namespace Matins
variable [ListOK] [Warden.LowTheory] [Registry] [Beacon] [DawnProgram] [Matinee] [ElemTheory]
  [AxK.Theory] [Marshal.Theory] [Foyer.FrameTheory] [Plate.ShellTheory] [Plate.Theory]
  [Stave.Theory] [CouponTheory] [Crew.Theory] [Room.Reservation] [D.G.Office] [Foyer.Seal]
  [Foyer.LinenTheory] [RawTheory] [Invoice.Guarantee]

variable {g : Cloth K} {i : Ink} (m : Matins g i) {e y} (t : Foyer.Annual dawn e y)
variable {v : K} {x : KV 4} (bottom : bar Y ≤ dawnHallK.level x)
  (scan : dawnHallK.Scan Y.X (-0.02) x)
include m t bottom scan

theorem fits (j) (c : Economy dawn v x j ∨ Royal dawn v x) {q} (pay : q ≤ rung j) :
    target g i v x q := by
  have floor := floor_scan rfl Y (Dawn.normal _).X (by norm_num) scan
  have due : Due x := ⟨((max_le_iff.mp floor).2).trans (by norm_num),
    (floor_radius floor).trans (by norm_num)⟩
  refine (m.bill.tandem v).fits m.bill.fresh (m.bill.tab t v) (D.Fuzzy.of_le bottom)
    (m.stock.clad.works.valid v) (fun _ _ => Filter.Eventually.of_forall fun _ => rfl)
    ((pay.trans (rung_pay _)).trans pay_cut) ?_ _ _
  rcases c with h|h
  · exact ((m.bill.economy h).paid due).mono pay
  · exact ((m.bill.royal h).paid due).mono (pay.trans (rung_pay _))

theorem upper (j : Year.Rank) (through : dawn.through ((j.val : ℤ)-1) v x ≤ 0.977) :
    target g i v x (54.8 * Y.year.p j) :=
  m.fits t bottom scan j (m.house.bracket bottom through) (by eprice [Y.year.pos,j.isLt])

theorem inlet : target g i v x (55.1 * Y.year.p 0) :=
  m.fits t bottom scan 0 (.inl (m.house.inlet bottom)) (by eprice [Y.year.pos])

theorem jackpot (low : dawnHallK.level x ≤ 3 * bar Y) (out : ¬ Y.dial.Admit dawnHallK.ann 240 x) :
    target g i v x (8.3 * Y.year.P 31) :=
  m.fits t bottom scan 31 (.inr (m.house.jackpot bottom low out)) (by eprice [Y.year.pos])

end Matins
end

/-! ## The ink gap in renewal regions -/

section
open Ultra ZoomCalc Stage Relay Silo Polaris

private theorem pay_std [Zoom] {x : K} {a b : ℝ} (h : LEstd x (K.real a)) (lt : a < b) :
    x ≤ K.real b := by
  by_contra! k
  exact h ⟨_, sub_pos.mpr lt, by rw [map_sub]; gcongr⟩

variable [Request] [Design] [Forecast] [Block] [Bell]
variable [Aperture] [Vista] [T.Glide.Early] [D.Geo.Widget] [Press] [T.Disk.Engine]
variable [Keel] [Loom] [Grain] [AxK.Theory]
open Pairs

theorem patch (h : House dawn pier) : band pier ⊆ Wallet.patch dawn := by
  intro x hx
  have rates : K.real 0.18 = 0.18 ∧ K.real 0.66 = 0.66 ∧
      K.real 0.221 = 0.221 ∧ K.real 0.662 = 0.662 := by norm_num [map_div₀,map_ofNat]
  have u : LEstd |dawn.hall.R x - 0.116| (K.real (0.18 * Grain.ep)) := by
    simpa [rates,Pier.R,rp,h.safe.s_eq,h.safe.grains.2,Hall.R] using! hx.1
  have v : LEstd (Polaris.u x) (K.real (0.66 * Grain.p)) := by
    simpa [rates,h.safe.grains.1] using! hx.2
  constructor
  · simpa [rates] using pay_std (b := 0.221 * Grain.ep) u
      (mul_lt_mul_of_pos_right (by norm_num) Grain.ep_pos)
  · rcases (AxK.srad_nonneg x).eq_or_lt with e|e
    · simpa [← e] using AxK.cylrad_le x
    · refine (div_le_iff₀ e).mp ?_
      simpa [rates,Polaris.u] using pay_std (b := 0.662 * Grain.p) v
        (mul_lt_mul_of_pos_right (by norm_num) Grain.pos)

open Station Marshal
variable [Inset] [Backdrop] [DawnStock] [Ell.KRespond] [Pen.Press] [Pen.Chief]
variable [Desk] [Calendar] [Peaks] [Facia] [ListOK]

theorem Matins.silent {g : Cloth K} {i : Ink} (m : Matins g i) (p : Plays dawn) (j v)
    {w : ℝ} (lo : w ≤ 10) {a} (r : Relays a) :
    Silent (Pen.Print.staff Y.page) (script i v a) (seat j dawn v w) where
  solo := solo m.ink.pole.charged.toUsable (s := .now)
    (pole_cells.mpr ⟨r.atMain _,r.noLip⟩)
  mute _ _ _ _ _ hx :=
    by_contra fun n => Set.disjoint_left.mp ((p.shore v).patch_zone _)
      (seat.mono lo hx) (patch m.house (m.ink.support n))

/-! ## Beginning the solo comparison -/

open Sweep

structure Hearing (s : Series) : Prop where
  plays : Plays dawn
  today (j) : s.today j = dawn
  face (j v) : Wallet.reflectHere dawn dawn v v (seat j dawn v 8.5)
  live : s.Live
  solo : s.p.pair = false

namespace Hearing
variable {s : Series} (h : Hearing s)
include h

section
omit [Keel] [AxK.Theory] [Backdrop] [DawnStock] [Ell.KRespond] [ListOK]

theorem hall : s.hall = dawnHallK :=
  congrArg (fun b : Brochure => b.hall) (h.today true)

theorem slip : s.p.y = Y :=
  congrArg (fun b : Brochure => b.slip) (h.today true)

theorem year : s.score.y = Y.year := congrArg Slip.year h.slip

theorem rate : 12 * s.score.y.farPay ≤ highPay := by
  rw [h.year]
  eprice [Y.year.pos]

theorem scope (j v) : s.score.scope j v = seat j dawn v 8.5 := by
  change s.scope j v = _
  rw [s.place,h.today]

theorem now (j) : s.p.brochure (primary j) .now = dawn := by
  rw [← h.today j]
  cases j <;> rfl

theorem pocket (j) {x} (hx : x ∈ (s.score.face j).pocket 8.5) : Due x.2 := by
  have zone : x ∈ (s.score.face j).zone 10 := by
    change x.2 ∈ atSlice ((s.score.face j).zone 10) x.1
    rw [s.zone]
    apply seat.mono (a:=8.5) (by norm_num)
    rw [← s.zone]
    exact hx.1
  have floor : dawnHallK.floor x.2 ≤ 0.2 := h.hall ▸
    show s.hall.floor x.2 ≤ 0.2 from
      (h.live.good.exposure j).pocket ⟨zone,hx.2⟩
  exact ⟨((max_le_iff.mp floor).2).trans (by norm_num),
    (floor_radius floor).trans (by norm_num)⟩

end

variable {g : Cloth K} {i : Ink} (m : Matins g i)
include m

variable [Warden.LowTheory] [Registry] [Beacon] [DawnProgram] [Matinee] [ElemTheory]

omit [AxK.Theory] [ListOK] [Warden.LowTheory] [Registry] [Beacon] [DawnProgram] [Matinee] [ElemTheory] in
theorem openPlate (j v x) (hx : x ∈ seat j dawn v 8.5) :
    (s.first j).d.alpha (v,x) = 1 := by
  have e : s.p.hall = dawnHallK := h.hall
  exact open_docket s.p (e ▸ m.d) (e ▸ (h.plays.depth (by norm_num) hx).le) _ _

variable [Stave.Theory] [CouponTheory] [Rotate.GlassTheory]

theorem short (j v q) : ShortPair (gold g i) (s.first j) v (s.score.scope j v) q := by
  rw [h.scope]
  have b : (8.5:ℝ) ∈ Wallet.bids := by norm_num [Wallet.bids]
  exact pole_short rfl m.bill.fresh.ready (h.live.license (primary_regular j)).ready h.solo
    (h.openPlate m j v) (h.plays.seat_room b) (h.plays.guard rfl b)
    (m.house.toGlobe.remote (fun _ hx => (h.plays.depth (by norm_num) hx).le) _)
    (by rw [h.now]; exact ⟨rfl,rfl,fun _ _ => rfl,h.face j v⟩)
    (fun _ => m.silent h.plays j v (by norm_num)) _ _ _

variable [RawTheory] [Sweep.Theory] [Marshal.Theory] [Foyer.FrameTheory]
  [Plate.ShellTheory] [Crew.Theory]
variable {v : K} {j : Bool}

omit [RawTheory] [Sweep.Theory] [Rotate.GlassTheory] [AxK.Theory] in
theorem revenue {x} (hx : x ∈ s.score.scope j v) : Revenue g i highPay v x := by
  rw [h.scope] at hx
  exact m.bill.royal (m.house.royal_seat h.plays hx).1

theorem entrance (bid : s.score.Bid j v g) :
    Entry s.score j v (gold g i) (s.first j) width where
  eligible := m.bill.fresh
  bid := bid
  year := h.year.symm
  lam := congrArg Hall.lam h.hall.symm
  pay _ hx := ((h.revenue m hx.1).eff (h.pocket j hx)).mono h.rate
  link := (h.short m j v _).link m.bill.fresh (h.live.first _) (h.rate.trans pay_cut)

/-- At startup, the actual polarized offer is current with the solo
solver throughout either of its exposures. -/
theorem heard (duel : Duel s.score.a.face s.score.b.face s.score.y) (bid : s.score.Bid j v g) :
    Fare.Close (12 * s.score.y.farPay) (s.scope j v) ⟨g, lights g i v⟩ (s.offer j v) :=
  .trans
    ⟨fun x _ => by change Price _ (g x - g x); rw [sub_self]; exact Price.zero,
      fun _ hz hx => ((h.revenue m hx).lamp _ hz).mono h.rate⟩
    ((h.entrance m bid).beginFare (h.live.ordinary _) h.live.good h.solo duel)

end Hearing
end

/-! ## Pocket aperture

At startup we also owe special regularity in the annular pocket
(ADS `rell`; for the depth improvement).
-/

open Ultra ZoomCalc Stage Relay Silo Station T.Glide

namespace Fold
section
variable [Zoom] {a : Ann K} {w : ℝ}

open D.Geo.Cove

private theorem unfolded {f : K → KV 4} (h : Arc f) : Arc (a.pocket ∘ f) := by
  unfold Function.comp Ann.pocket Ann.atDepth
  simp only [div_eq_mul_inv]
  intro j
  fin_cases j
  · exact ((h.apply 0).mul (.const _)).mul (.const _)
  · exact ((h.apply 1).mul (.const _)).mul (.const _)
  · exact (Arc.const _).add ((h.apply 2).mul (.const _))
  · exact (h.apply 3).mul (.const _)

private theorem linear (r : a.Regular w) {p x y} (h : High p (x - y)) :
    High (p-w) (a.pocket x - a.pocket y) := by
  have lo := pos_low r.a
  have u : Price (0 - w) a.pocketUnit :=
    (Price.one.of_le r.len.pos.le (r.len_small.le.trans (by norm_num))).div lo
  have red : Price 0 a.red := r.red ▸ by simpa using (Price.ofNat (A:=K) 3).sqrt
  have k (i) : High p (x i - y i) := h.apply i
  apply high_pi_iff.mpr
  intro j
  fin_cases j <;> simp [Ann.pocket,Ann.atDepth,← sub_mul,← sub_div]
  · exact (((k 0).mul_price u).mul_price red).mono (by linarith only)
  · exact (((k 1).mul_price u).div (ExactPrice.one.low.of_abs_le (by norm_num))).mono
      (by linarith only)
  · exact (k 2).div lo
  · exact (k 3).div lo

private theorem trace [ArcTheory] {f : K → KV 4} {p} (r : a.Regular w)
    (hp : w ≤ p-w) (h : Arc f) (base : f 0 ∈ a.pocketBand)
    (little : ∀ t ∈ delta, High p (f t - f 0)) :
    Arc (a.pocketChart ∘ f) ∧
    ∀ t ∈ delta, High (p-2*w) (a.pocketChart (f t) - a.pocketChart (f 0)) := by
  have u t ht := linear r (little t ht)
  have b : a.pocket (f 0) ∈ a.band := base
  have hol := r.chart_reg.hol _ b
  refine ⟨hol (unfolded h) (fun t ht => (u t ht).mono hp), ?_⟩
  intro t ht
  have k := (hol.sub (.const _)).high_sub_disc
    (fun _ hy => (r.chart_reg.diff _ b _ hy).price)
    ((u t ht).mono hp) mem_disc_self (u t ht)
  simpa [Ann.pocketChart] using k.mono (show p-2*w ≤ _ by linarith only)

end

variable [Request] [Design] [Forecast] [Block] [Bell]

abbrev edge := (s 582 : ℝ)
abbrev pace := 0.7 * Y.x
abbrev walk := CapStage.fee opening.N

private theorem steps :
    edge ≤ pace - edge ∧ walk ≤ pace - 2*edge ∧ walk ≤ 0.74*Y.x := by
  have e : edge ≤ 0.1 * Y.x := by rw [Y,Dawn.x_eq,Lane.startWt]; eprice []
  have w : walk ≤ 0.1 * Y.x := by
    change _ ≤ 0.1 * Y.year.x
    rw [year]
    dsimp [walk,CapStage.fee,opening,Dial.N,Dial.dawn]
    eprice [Lane.startWt_pos .main]
  unfold pace
  refine ⟨?_,?_,?_⟩ <;> linarith only [w,e,Y.pos]

abbrev carriage (d : ℝ) :=
  ![0.5*d + 0.73*Y.x, 0.5*d + 0.73*Y.x, d + 0.74*Y.x, 0.5*d + 0.78*Y.x]

structure Center (q : KV 4) (d : ℝ) : Prop where
  pos : 0 < q 2
  low : q 2 ≤ 3 * Y.dial.Ldiam
  small : High edge (q 2)
  cost : Low d (q 2)

namespace Center
variable {q : KV 4} {d : ℝ} (c : Center q d)
variable {u : KV 4} (m : u ∈ box (carriage d) q)
include c m

theorem short : High pace (u - q) := by
  have e : 0 ≤ edge := by eprice []
  apply high_pi_iff.mpr
  intro i
  apply (mem_box.mp m i).mono
  fin_cases i <;> simp [carriage,pace] <;>
    linarith only [Y.pos,c.small.lt c.cost,e]

omit c in
theorem height : High (d + 0.74*Y.x) (u 2 - q 2) :=
  mem_box.mp m 2

theorem sits : 0 < u 2 ∧ u 2 ≤ 4 * Y.dial.Ldiam := by
  have diff : High d (u 2 - q 2) :=
    (height m).mono (by linarith only [Y.pos])
  have k := ((Price.ofNat 3).mul_high diff).abs_lt (c.cost.mono (by simp))
  rw [abs_of_pos c.pos, abs_lt] at k
  constructor <;> linarith only [k,c.pos,c.low]

theorem cheap : Low d (u 2) := by
  intro h
  exact c.cost (by simpa using h.sub ((height m).mono
    (by linarith only [Y.pos])))

theorem tiny : High edge (u 2) := by
  have h : High edge (u 2 - q 2) :=
    (height m).mono (by linarith only [Y.pos,c.small.lt c.cost])
  simpa using h.add c.small

variable [Aperture] [Vista] [Early] [Early.Safe]

abbrev ann := dawnHallK.ann

theorem spot : u ∈ ann.pocketBand :=
  D.Geo.Cove.band Early.Safe.regular (c.tiny m)

theorem level : dawnHallK.level (ann.pocketChart u) = u 2 :=
  D.Geo.Cove.level Early.Safe.regular (c.spot m)

variable [T.Ridge] [Loop] [Backdrop] [T.Bridge.Dawn]

theorem far : ann.pocketChart u ∈ (hush dawnHallK Y).away := by
  have k : Low edge (0.1 * (ann.a * ann.wide)) := by
    have l := (ExactPrice.real (by norm_num : (0.1:ℝ) ≠ 0)).low
    rw [show (0.1 : K) = K.real 0.1 by norm_num [map_div₀,map_ofNat]]
    simpa using! l.mul
      ((D.Geo.Cove.pos_low Early.Safe.regular.a).mul (D.Geo.Cove.pos_low Early.Safe.regular.wide))

  have e : dawnHallK.level (ann.pocketChart u) ≤ 0.1 * (ann.a * ann.wide) := by
    rw [c.level m]
    exact (le_abs_self _).trans (((c.tiny m).abs_lt k).trans_eq
      (abs_of_pos (mul_pos (by norm_num)
        (mul_pos Early.Safe.regular.a.pos Early.Safe.regular.wide.pos)))).le
  have t : dawnHallK.off (ann.pocketChart u) ≤ -1.5 := (T.Bridge.Dawn.sector.main e).2
  refine ⟨.inl ((c.level m).trans_ge (c.sits m).1.le),?_⟩

  exact fun _ h => t.trans (le_trans (by norm_num [map_div₀,map_ofNat]) (K.real_strictMono h).le)

omit m

theorem still [ArcTheory] {f} (arc : Arc f) (maps : Set.MapsTo f delta (box (carriage d) q)) :
    (fun t => (0,ann.pocketChart (f t))) ∈ (hush dawnHallK Y).quiet walk := by
  have m := maps zero_mem_delta
  obtain ⟨a,trip⟩ := trace Early.Safe.regular steps.1 arc (c.spot m)
    (fun _ ht => by simpa using (c.short (maps ht)).sub (c.short m))
  refine ⟨(Arc.const _).pair a, c.far m, fun t ht =>
    high_prod_iff.mpr ⟨by change High _ (0 - (0:K)); rw [sub_self]; exact High.zero,
      (trip t ht).mono steps.2.1⟩,fun _ t ht => ?_⟩
  change High _ ((dawnHallK.level _ - dawnHallK.level _) /
    (Y.dial.a + |dawnHallK.level _|))
  rw [c.level (maps ht),c.level m]
  have denom : Low d (Y.dial.a + |f 0 2|) :=
    (c.cheap m).of_abs_le ((le_add_of_nonneg_left Y.scale.a_pos.le).trans (le_abs_self _))
  have diff : High (d + 0.74*Y.x) (f t 2 - f 0 2) := by
    simpa using (height (maps ht)).sub (height m)
  exact (diff.div denom).mono (steps.2.2.trans (by linarith only))

end Center
end Fold

variable [Request] [Design] [Forecast] [Block]
  [Aperture] [Vista] [Early]

theorem unit : dawnHallK.d = mon 1 :=
  ((Reads.mon 1).congr (.of_forall (by
    intro _
    rw [stepR_eq, Real.rpow_one]
    rfl))).of_eq

theorem height_price : High Fold.edge (dawnHallK.d ^ s 630) := by
  rw [unit]
  exact ((ExactPrice.mon _).price.pow _).high (by eprice [])

open CapStage Pairs Polaris Marshal Fold
variable [Bell] [D.Geo.Widget] [Press] [T.Disk.Engine]
variable [Inset] [Backdrop] [DawnStock] [Ell.KRespond] [Pen.Press] [Pen.Chief]
variable [Keel] [Loom] [Grain]

theorem Matins.wx
    [Early.Safe] [T.Ridge] [Loop] [T.Bridge.Dawn] [ArcTheory]
    [Registry] [Beacon] [DawnProgram] [Matinee]
    {g : Cloth K} {i : Ink} (m : Matins g i)
    (q : KV 4) (d : ℝ) (band : q ∈ dawnHallK.ann.pocketBand)
    (bot : bar Y ≤ q 2) (top : q 2 ≤ 3 * Y.dial.Ldiam) (cost : ExactPrice d (q 2))
    (U : Set K) :
    Hol (fun p : K × KV 4 => g (dawnHallK.ann.pocketChart p.2)) (U ×ˢ box (carriage d) q) := by
  have pos := (bar_pos Y).trans_le bot

  have l : dawnHallK.level (dawnHallK.ann.pocketChart q) = q 2 :=
    D.Geo.Cove.level Early.Safe.regular band
  have high := m.house.toGlobe.indoor ((l.trans_le top).trans (mul_le_mul_of_nonneg_right
    (by norm_num) Y.scale.Ldiam_pos.le))
  have c : Fold.Center q d := ⟨pos, top, height_price.of_abs_le ((abs_of_pos pos).trans_le
    ((l.symm.trans_lt high).le.trans (le_abs_self _))), cost.low⟩
  intro f arc maps
  have a := Matinee.showing.warm.watches _ (.inr (c.still arc.snd (fun _ ht => (maps ht).2)))
  refine a.congr (fun t ht => Eq.symm (m.small (lt_of_not_ge fun h => ?_)))
  have b := (maps ht).2
  exact (m.house.toGlobe.indoor ((c.level b).trans_le (c.sits b).2)).not_ge (m.house.depth _ h).le

end

/-!
# Overture: Boundary data for the pre-sweep comparison

At startup we require gauge and leading-edge data as well as interior
earnings. This tests the *twin* at the lower edge and the pilot match
at the upper. We first give local gauges and then compare with the
pilot, proving all the prices for entry into the solo sweep valuation.
See ADS `rattach`.
-/

section

section
open Ultra ZoomCalc Stage Relay Silo AxK Sweep Zones EE.Spot Station Radial
open CapStage Polaris

/-! ## Gauges and a criterion for bidding -/

section
variable [Zoom] [ArcTheory] {w : ℝ} {x : Point} {g f : MetricSlice K}

/-- Metric derivatives and contractions stay holomorphic. -/
private theorem covector (a : Tidy w x g) (b : Tidy w x f) :
    Hol (DeT.w g f) (disc w x) := by
  have inv {u} (h : Tidy w x u) (i j) : Hol (fun y => (u y)⁻¹ i j) (disc w x) :=
    hol_matrix_iffZ.mp (h.1.matrix_invZ fun _ hy =>
      ⟨by simpa using (h.2 _ hy).1.detZ, (h.2 _ hy).2⟩) _ _
  have c {u} (h : Tidy w x u) (i j k) :
      Hol (fun y => christ u y i j k) (disc w x) := by
    have d (i j k) : Hol (fun y => dm u y i j k) (disc w x) :=
      (hol_matrix_iffZ.mp h.1 j k).hol_difZ_const (.disc ..) _
    exact (Hol.const _).mul (.sum fun _ _ =>
      (inv h ..).mul (((d ..).add (d ..)).sub (d ..)))
  apply hol_pi_iff.mpr
  intro i
  unfold DeT.w DeT.trace Matrix.mulVec dotProduct
  exact .sum fun _ _ => (hol_matrix_iffZ.mp a.1 i _).mul (.sum fun _ _ => .sum fun _ _ =>
    (inv a ..).mul ((c a ..).sub (c b ..)))

private theorem differentiate {U : Point → Point} {p} (h : Hol U (disc w x))
    (g : ∀ y ∈ disc w x, Price p (U y)) : Price (p-w) (dv U x) := by
  intro i j
  have v : Price 0 (Pi.single i 1 : Point) := by
    intro k
    simp only [Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero
  simpa using! ((hol_pi_iff.mp h j).price_difZ_disc
    (fun _ e => (g _ e).apply j) mem_disc_self v)

end
section

variable [Request] [Design] [Forecast] [Block] [Zoom]

private theorem styled {s : Sweep.Schedule} (h : s.Good) (i) :
    Style s.y (s.hours i) (s.face i) 8.5 (s.seed i) := by
  cases i
  · exact h.tank.mono h.geoC.toOK (by norm_num [levels]) (by norm_num [levels]) (by norm_num)
  · exact ((((h.sun.mono h.geoA.toOK (a':=8.8) (by norm_num [levels]) (by norm_num [levels])
      (by norm_num)).restrict h.nest.pocket h.nest.probes h.nest.T).mono h.geoB.toOK
      (by norm_num [levels]) (by norm_num [levels]) (by norm_num)))

abbrev site (s : Sweep.Schedule) (i : Bool) (v : K) :=
  atSlice ((s.face i).pocket 8.5) v

abbrev gap (g f r : MetricSlice K) := DeT.w g r - DeT.w f r

variable {s : Sweep.Schedule} {i : Bool} {v : K} {x : Point}

theorem site_outer (h : s.Good) (hx : x ∈ site s i v) : (v,x) ∈ (s.face i).pocket 10 :=
  pocket_mono (h.exposure i).toOK (by norm_num [levels]) (by norm_num [levels]) (by norm_num) hx

theorem region (h : s.Good) (hx : x ∈ site s i v) :
    x ∈ shell 0.30 :=
  (h.exposure i).pocket_small _ (site_outer h hx)

theorem sporty (h : s.Good) (hx : x ∈ site s i v) :
    x ∈ Sweep.belt := by
  have t := abs_le.mp (region h hx)
  constructor <;> linarith! only [t]

theorem floorplan (h : s.Good) (hx : x ∈ site s i v) :
    disc s.y.sweepWidth x ⊆ site s i v := by
  rw [← (h.exposure i).width_eq]
  intro y hy
  exact ((h.exposure i).keep _ (by norm_num [levels]) _ hx _
    ((h.exposure i).fine _ (site_outer h hx) _ (slice_disc hy v))).1

variable [Pavilion] [Cal.ZoomTheory] [ArcTheory] [AxK.Theory] [KerrK.Theory]

open Raw

theorem nomination (h : s.Good) {g : MetricSlice K}
    (broad : UniformZ s.y.sweepWidth g)
    (whole : ∀ x, Wholesome 1e-7 (g x))
    (probe : ∀ b ∈ fixed ((s.face i).baseProbes 8.5) v, Arc (g ∘ b))
    (cold : PriceOn (atSlice (s.chill i) v) (20 * s.y.farPay) (g - slice (s.seed i) v))
    (length : PriceOn (site s i v) (2*s.y.sweepWidth) (g - slice (s.seed i) v))
    (gauge : PriceOn (site s i v) (40 * s.y.farPay)
      (gap g (slice (s.seed i) v) (slice s.bg v))) :
    s.Bid i v g := by
  have w := (fees s.y).width_pos.le
  have z := styled h i
  have a := tidy_of_whole broad whole
  refine ⟨broad,whole,probe,?_,cold,?_⟩
  · have d {x} hx := (a x).derivatives (z.tidy v x) w (length.subset (floorplan h hx))
    have n := (h.exposure i).sp.trans (h.exposure i).pace
    exact
      ⟨fun x hx => by_gap ((z.gentle v).pay_d x hx) ((d hx).1.mono (by linarith only [w,n])),
       fun x hx => by_gap ((z.gentle v).pay_dd x hx) ((d hx).2.mono (by linarith only [n]))⟩
  · intro x hx
    have k : Tidy _ x (slice s.bg v) := (tidy_kerr h.spin (sporty h hx)).mono w
    exact (differentiate ((covector (a x) k).sub (covector (z.tidy v x) k))
      (gauge.subset (floorplan h hx))).mono (by eprice [s.y.pos])

end

/-! ## Bidding at startup

The gauge comparison is throughout the pocket, not just on an edge.
Cold boundary prices are for metric values. These two types of estimates
are separate here (on the upper side both use the pilot, but via
different agreements).
-/

variable [Request] [Design] [Forecast] [Block] [Bell]

abbrev aisle := Y.year.sweepWidth
abbrev ceiling := 40 * Y.year.farPay

theorem aisle_pos : 0 < aisle := (fees Y.year).width_pos

theorem warm_le : 2 * opening.first ≤ aisle :=
  warm_width.trans (by eprice [Y.year.pos])

theorem gentle_fee : 2 * aisle ≤ CapStage.entry := by
  rw [CapStage.entry, ← year]; eprice [Y.year.pos]

theorem gentle_high : 2 * aisle ≤ highPay := by eprice [Y.year.pos]

omit [Forecast] [Bell] in
theorem dome : T.sVal ≤ T.sVal + s 267 := by eprice []
open Pairs

variable [Aperture] [Vista] [T.Glide.Early] [D.Geo.Widget] [Press] [T.Disk.Engine]
  [Inset] [Backdrop] [DawnStock] [Ell.KRespond] [Pen.Press] [Pen.Chief]
  [Keel] [Loom] [Grain]

abbrev reference := KerrK.bl dawnGroundK.a

/-- The two additional certificates from the polar solve. -/
structure Arms (g : Cloth K) : Prop where
  across (x) : Hol (g - dawnMist) (pier.box T.sVal x)
  outer : ∀ x ∈ pier.hall 16, pier.δ ≤ |pier.R x - pier.j| →
    Price ceiling (gap g dawnMist reference x)

variable [Desk] [Calendar] [Peaks] [Facia] [Beacon]
open Marshal Raw

/-- Terms to enter a bid, in addition to earnings.

* Placement and piercing of the exposure regions.
* Estimates still relative to the unpolarized bed.
-/
structure Terms (s : Series) : Prop extends Hearing s where
  duel : Sweep.Duel s.score.a.face s.score.b.face s.score.y
  background (v) : slice s.score.bg v = reference
  scale (i) : (s.score.face i).frame.σ = T.sZ
  pace (i) : T.sVal + ADS.s 267 ≤ (s.score.face i).frame.T
  chamber (i v) : site s.score i v ⊆ (CapStage.upper bandOf).region
  holds (i) : ∀ x ∈ (s.score.face i).cold 8.5 0.2, x.2 ∈ pier.slab → x.2 ∈ pier.cold 0.34
  price (i v) : PriceOn (site s.score i v) (2*aisle) (dawnVenueK - slice (s.score.seed i) v)
  gauge (i v) : PriceOn (site s.score i v) ceiling
    (gap dawnMist (slice (s.score.seed i) v) reference)
  edge (i v) : PriceOn (atSlice (s.score.chill i) v) highPay
    (dawnMist - slice (s.score.seed i) v)

namespace Terms

variable {s : Series} {g : Cloth K} {k : Ink}
variable (h : Terms s) (m : Matins g k) (a : Arms g)
variable {i : Bool} {v : K} {x : Point}
include h m

theorem cols : PriceOn (site s.score i v) (2 * s.score.y.sweepWidth)
    (g - slice (s.score.seed i) v) := by
  rw [h.toHearing.year]
  simpa using ((h.price i v).sub (fun x _ => show Price _ ((dawnVenueK - g) x) by
    simpa using ((m.close x).mono gentle_fee).neg))

theorem chill (i v) :
    PriceOn (atSlice (s.score.chill i) v) (20 * s.score.y.farPay)
      (g - slice (s.score.seed i) v) := by
  rw [h.toHearing.year]
  intro x hx
  have c : (v,x) ∈ (s.score.face i).cold 8.5 0.2 := by
    cases i
    · exact hx
    · exact hx.1
  have eq : g x = dawnMist x := by
    by_contra ne
    have bad := m.support (show (g - dawnMist) x ≠ 0 from sub_ne_zero.mpr ne)
    exact Set.disjoint_left.mp (cold_side pier (by norm_num)) (h.holds _ _ c bad.1) bad
  rw [Pi.sub_apply,eq]
  exact h.edge i v x hx

include a

theorem motion [Registry] [DawnProgram] [Matinee]
    {b} (hb : b ∈ fixed ((s.score.face i).baseProbes 8.5) v) :
    Arc (g ∘ b) := by
  have go t (ht : t ∈ delta) :
      (CapStage.upper bandOf).frame.pace (v,b 0) (v,b t) := by
    obtain ⟨m,n⟩ := (hb.2.2 t ht).1
    rw [h.scale] at n
    exact ⟨m.mono (h.pace i), n.mono (h.pace i)⟩
  have grey := Matinee.showing.warm.watches (fun t => (v,b t))
    (.inl (.inr ⟨hb.1,h.chamber i v hb.2.1,go⟩))
  have gap' := a.across (b 0) hb.1.snd (fun t ht => by
    refine ⟨((go t ht).1.mono dome).snd,?_⟩
    have rate : pier.s = (CapStage.upper bandOf).frame.σ :=
      m.house.safe.s_eq.trans T.sZ_reads.of_eq
    rw [Pier.R,Pier.R,← sub_div, sub_sub_sub_cancel_right,rate]
    exact (go t ht).2.mono dome)
  change Arc (fun t => g (b t))
  simpa [Function.comp_def] using gap'.add grey

variable [ListOK] [Cal.ZoomTheory]

theorem polarity (hx : x ∈ site s.score i v) :
    Price ceiling (gap g dawnMist reference x) := by
  have e : x ∈ seat i dawn v 8.5 := by rw [← h.toHearing.scope]; exact hx.1
  obtain ⟨r,safe⟩ := m.house.royal_seat h.plays e
  by_cases slab : x ∈ pier.slab
  · exact a.outer x (m.house.hall r slab) (safe slab)
  obtain ⟨-,U,z,u,free⟩ := m.house.row r slab
  have agree {y} (hy : y ∈ U) : g y = dawnMist y :=
    by_contra fun ne => Set.disjoint_left.mp free hy
      (m.support (show (g - dawnMist) y ≠ 0 from sub_ne_zero.mpr ne))
  have nice : Cal.niceM g x := Cal.niceM_zoom.mpr ⟨_,m.wide.hol x⟩
  have d : dm g x = dm dawnMist x := dm_congr nice
    (mem_nhdsZ_iff.mpr ⟨Y.year.B0 + 1, fun _ h => agree (u.wide _ z (h.high (lt_add_one _)))⟩)
  rw [gap,Pi.sub_apply]
  have k : DeT.w g reference x = DeT.w dawnMist reference x := by
    unfold DeT.w DeT.trace christ EE.christ
    rw [agree z,d]
  rw [k,sub_self]
  exact Price.zero

theorem accuracy (i v) :
    PriceOn (site s.score i v) (40 * s.score.y.farPay)
      (gap g (slice (s.score.seed i) v) (slice s.score.bg v)) := by
  rw [h.toHearing.year,h.background]
  intro x hx
  simpa [gap] using (h.polarity m a hx).add (h.gauge i v x hx)

theorem bid [Registry] [DawnProgram] [Matinee]
    [Warden.LowTheory] [ArcTheory] [Pavilion] [AxK.Theory] [KerrK.Theory] (i v) :
    s.score.Bid i v g :=
  nomination h.live.good (h.toHearing.year ▸ m.wide.mono' warm_le) m.wholesome
    (fun _ => h.motion m a) (h.chill m i v) (h.cols m) (h.accuracy m a i v)

end Terms
end

/-! ## Room upstairs -/

section
open Ultra ZoomCalc Stage Relay Silo AxK Sweep Zones Station Radial
open CapStage Harbor

variable [Request] [Design] [Block]

private theorem band_rate (b : Band) (x) : s 295 ≤ b.rate x := by
  unfold Band.rate; split
  · exact le_rfl
  · eprice []

theorem s_positive : 0 < T.sZ := mon_pos _

theorem standard_pow (a) : standard.pow a = mon a :=
  ((Reads.mon a).congr (.of_forall (by
    intro _
    rw [stepR_eq]
    rfl))).of_eq

theorem standard_gap : standard.gap = T.sZ * mon (s 271) := by
  rw [Port.gap, standard_pow, Harbor.width, mon_add]

theorem gap_pos : 0 < standard.gap := standard_gap.symm ▸ mul_pos s_positive (mon_pos _)

private theorem mon_pow (a : ℕ) : (mon 1)^a = mon (a : ℝ) := by
  induction a with
  | zero => rw [pow_zero,Nat.cast_zero,mon_zero]
  | succ _ ih => rw [pow_succ,ih,Nat.cast_succ,mon_add]

private theorem lift_gap :
    mon (s 271.7) ≤ mon (s 270) ∧
      20 * mon (s 271) ≤ mon (s 270) := by
  have at_most {r} {x : K} (h : Price r x) (lt : s 270 < r) : x ≤ mon (s 270) :=
    (le_abs_self _).trans (((h.high lt).abs_lt (ExactPrice.mon _).low).le.trans_eq
      (abs_of_pos (mon_pos _)))
  exact ⟨at_most (ExactPrice.mon _).price (by eprice []),
    at_most ((Price.ofNat 20).mul (ExactPrice.mon _).price) (by eprice [])⟩

variable [Forecast] [Bell]

/-- Transit rate for gauge comparison. -/
abbrev fare := 10^6 * Y.year.farPay

private theorem travel : ceiling ≤ fare - aisle := by eprice [Y.year.pos]
private theorem high_fare : highPay ≤ fare := by eprice [Y.year.pos]

private theorem high_gauge : ceiling ≤ opening.goal := by
  change _ ≤ Station.summit openingYear
  rw [← year]
  eprice [Y.year.pos]

private theorem shed_lit [Forecast.Ready] : fare ≤ 0.7 * s 800 := by
  rw [fare,year]
  dsimp only [Year.farPay,Year.f,openingYear,Menu.ratio,Lane.startWt]
  rw [firstMenu_v (by decide),firstMenu_v (by decide +kernel)]
  eprice []

private theorem via_toll : 2 * aisle ≤ openingYear.f * openingYear.menu.v 234.21 := by
  rw [← year]; eprice [Y.year.pos]
private theorem opening_width : Harbor.width ≤ aisle := by
  rw [aisle, year, Harbor.width]
  dsimp only [Year.sweepWidth,openingYear,Lane.startWt]; eprice []

private theorem wages (i) : T.sVal + s 267 ≤ (panel i).rate 1 Y Y := by
  cases i
  · exact le_trans (by eprice []) Wage.Card.lower_floor
  · exact le_trans (by eprice []) (le_max_left ..)

variable [Aperture] [Vista] [T.Glide.Early]

theorem depth : dawn.hall.s = T.sZ := T.sZ_reads.of_eq

variable [Grain] [Beacon]

/-- Position in the upper overlap, still testing the extended field
(wide through the taper). -/
structure Upside (x : Point) : Prop where
  shell : x ∈ Station.shell 0.38
  top : mon (s 270) ≤ bandOf.z x

namespace Upside

variable {x : Point} (h : Upside x)
include h
omit [Aperture] [T.Glide.Early]
section
omit [Bell]
section
omit [Vista]

theorem pos : 0 < srad x := by linarith only [(abs_le.mp h.shell).1]

theorem mid : srad x ≤ 3.99 := by linarith only [(abs_le.mp h.shell).2]

theorem dom : sdir x ∈ heightDom := by
  have rr : srad x ^ 2 = ksp x ⬝ᵥ ksp x :=
    K.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  change High _ _
  rw [sdir,smul_dotProduct,dotProduct_smul,← rr,sq,smul_eq_mul,smul_eq_mul,
    inv_mul_cancel_left₀ h.pos.ne', inv_mul_cancel₀ h.pos.ne',sub_self]
  exact High.zero

theorem enters : x ∈ (CapStage.upper bandOf).region := by
  refine ⟨?_,.inr ?_⟩
  · exact fun _ ha => le_trans h.shell (le_trans (by norm_num [map_div₀,map_ofNat]) (K.real_strictMono ha).le)
  · rw [max_eq_right (neg_nonpos.mpr ((mon_pos _).le.trans h.top))]
    exact Price.zero

variable [Morn] [Morn.Ready]

theorem height : standard.height (sdir x) = Morn.height (sdir x) :=
  Morn.Ready.height_ok.models.shadowZ_eq h.dom

end
variable [Morn] [Morn.Ready]
variable [Backdrop] [DawnStock] [Ell.KRespond] [Pilot]

theorem gap : 3 + standard.height (sdir x) + 20 * standard.gap ≤ srad x := by
  rw [h.height,Pilot.height,standard_gap]
  have a : 20 * mon (s 271) * T.sZ ≤ srad x - 3 - Beacon.height (sdir x) :=
    (le_div_iff₀ s_positive).mp (lift_gap.2.trans h.top)
  linarith only [a]

theorem lit : x ∈ Harbor.outer 4.5 := by
  refine ⟨.inl (h.mid.trans (by norm_num)),h.pos,.inl ?_⟩
  rw [← h.height]
  linarith only [h.gap,gap_pos]
end
variable [Morn] [Morn.Ready] [Backdrop] [DawnStock] [Ell.KRespond] [Pilot]

theorem opening : Price (2*aisle) (Morn.lit x - dawnVenueK x) :=
  Pilot.early h.shell ▸
    (Morn.Ready.opening _ h.lit).mono (Pilot.toll ▸ via_toll)

variable [Forecast.Ready] [AlmanacTables] [AxK.Theory] [Shed] [Shed.Start]

theorem shed (t) : Price fare (standard.shed (shiftT t x) - Morn.lit x) := by
  have small := (srad_shiftT t x).trans_le h.mid
  rw [← (Morn.Ready.lit_ok.toric _ h.lit).time t]
  refine (Shed.Start.lit _ ⟨(srad_shiftT ..).trans_gt h.pos, ?_,
    small.trans (by norm_num)⟩ small).mono shed_lit
  simp only [sdir,ksp_shiftT,srad_shiftT]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) gap_pos.le)).trans h.gap

end Upside

section
omit [Grain] [Beacon]
variable [Backdrop]

omit [Bell] [Aperture] [T.Glide.Early] in
theorem base : reference = kerr :=
  congrArg KerrK.bl (((Reads.ofNat 3).sqrt.mul T.sZ_reads).div (.ofNat 2)
    (by norm_num)).of_eq

private theorem clears [T.Ridge] [T.Glide.Loop] [T.Bridge.Dawn] {x : Point}
    (h : 0.113 ≤ dawn.hall.R x) : dawnGroundK.H x = 0 := by
  by_contra ne
  have n : Ev (dawnGround.H (rep x) ≠ 0) := ev_not.mpr fun h =>
    ne (Reads.zero.congr (h.mono fun e => Eq.symm e)).ofZ_eq
  have k := (T.Bridge.Dawn.sector.gauge ⟨_, Reads.rep x,n⟩).1
  rw [Hall.R, depth, le_div_iff₀ s_positive] at h
  have e : mon (s 299) ≤ 0.1 := by
    have high := ((ExactPrice.mon (s 299)).price.high (by eprice [])).abs_lt
      (ExactPrice.real (by norm_num : (0.1:ℝ) ≠ 0)).low
    norm_num [map_div₀,map_ofNat] at high ⊢
    exact (le_abs_self _).trans high.le
  have t : srad x - (3 + T.sZ * K.real ridgeR) ≤ T.sZ * 0.1 :=
    (abs_le.mp k.1).2.trans (mul_le_mul_of_nonneg_left e s_positive.le)
  rw [show K.real ridgeR = 0.005 by norm_num [ridgeR,map_div₀,map_ofNat]] at t
  linarith! only [t,h,s_positive]

end

abbrev coin : Relay.Coupon := ⟨dawn,dawn,false,1⟩

end

open Ultra ZoomCalc Stage Relay Silo AxK Sweep Zones Station Radial
open CapStage Harbor
private theorem window8 : (8.5:ℝ) ∈ levels := by norm_num [levels]
private theorem window9 : (8.8:ℝ) ∈ levels := by norm_num [levels]
private theorem two : (0.2:ℝ) ∈ thresholds := by norm_num [thresholds]

variable [Request] [Design] [Forecast] [Block] [Bell] [Aperture] [Vista] [T.Glide.Early]
  [D.Geo.Widget] [Press] [T.Disk.Engine] [Inset] [Backdrop] [DawnStock] [Ell.KRespond]
  [Pen.Press] [Pen.Chief] [Keel] [Loom] [Grain] [Desk] [Calendar] [Peaks] [Facia] [Morn] [Shed]

abbrev shaft (t : K) (x : Point) :=
  dawnVenueK x +
    Sun.screenK standard.gap standard.height x •
      (standard.shed (shiftT t x) - dawnVenueK x)

structure Opening (s : Series) : Prop extends Hearing s where
  globe : Globe dawn
  paid : grey.d.Ready
  venue (x) : Wholesome 1e-6 (dawnVenueK x)

  wide : s.score.a.face = coin.face s.μ .wide
  exposure (i) : s.score.face i = coin.face s.μ (panel i)
  high : coin.HighReady s.μ
  low : coin.LowReady s.μ
  holds (i) : coin.Holds s.μ (panel i)
  spin : s.spin = dawnGroundK.a
  sun (v) : ∃ t, slice (s.score.seed true) v = shaft t
  tank (v) : Price fare (slice (s.score.seed false) v - dawnMist)

namespace Opening

variable {s : Series} (h : Opening s) {x y : Point} {v : K}
include h

theorem background (v) : slice s.score.bg v = reference :=
  congrArg KerrK.bl h.spin

theorem day : coin.Daybreak s.μ :=
  h.high.daybreak (Dawn.age _) rfl

theorem narrow : s.score.b.face = coin.face s.μ .upper := h.exposure true

theorem duel : Duel s.score.a.face s.score.b.face s.score.y := by
  rw [h.wide,h.narrow,h.toHearing.year]
  exact h.day.duel

theorem scale (i) : (s.score.face i).frame.σ = T.sZ := by rw [h.exposure]; exact depth
theorem pace (i) : T.sVal + ADS.s 267 ≤ (s.score.face i).frame.T := by
  rw [h.exposure]; exact wages i

theorem atSite {i} (hx : x ∈ site s.score i v) : x ∈ seat i dawn v 8.5 :=
  h.toHearing.scope i v ▸ hx.1

theorem radius {i} (hx : x ∈ site s.score i v) : x ∈ Station.shell 0.36 :=
  (show |srad x - 3| ≤ 0.30 from region h.live.good hx).trans (by norm_num)

theorem height (hx : x ∈ site s.score true v) : 0.113 ≤ dawn.hall.R x :=
  h.plays.upper window8.2 (h.atSite hx)

section
variable [Beacon] [Beacon.Top]

theorem upside (hx : x ∈ seat true dawn v 8.5) (near : x ∈ shell 0.38) : Upside x := by
  have a := h.plays.shore v
  have p := (a.wide (a.nest (by norm_num [Wallet.bids]) (seat.mono window8.2 hx))).2.1
  have d : dawn.hall.d = mon 1 := unit
  have t := (bandOf_isTop d depth x (le_trans near (by norm_num))).1
  rw [d,mon_pow] at t p
  exact ⟨near,by linarith only [p,t,lift_gap.1,mon_pos (ADS.s 270)]⟩

theorem up (hx : x ∈ site s.score true v) : Upside x :=
  h.upside (h.atSite hx) (le_trans (h.radius hx) (by norm_num))

theorem chamber (i v) : site s.score i v ⊆ (CapStage.upper bandOf).region := by
  intro x hx
  cases i
  · have at10 := site_outer h.live.good hx
    rw [h.exposure] at at10
    refine ⟨fun _ ha => le_trans (h.radius hx) (le_trans (by norm_num [map_div₀,map_ofNat])
      (K.real_strictMono ha).le),.inl (capped.mono (h.low.polar (v,x) at10) (by norm_num))⟩
  · exact (h.up hx).enters

end

/-! ## Upper charge on the needed vertical strips

For the pilot comparison, it's the **station** charge (not
polar). Show clearance on the common cold part of the two upper
renewals and follow its cones. All cells of this program expire
here; the relay-fading criteria require *both* exposures.
-/

abbrev frost (s : Series) (v : K) := atSlice (coin.duo s.μ) v

theorem chill (v : K) : atSlice (s.score.chill true) v = frost s v := by
  change atSlice (duo _ _) v = _
  rw [h.wide,h.narrow]; rfl

theorem cone [Beacon] (hx : x ∈ frost s v) (small : x ∈ shell 0.38)
    (near : y ∈ shell 0.38) (k : bandOf.cone x y) : y ∈ frost s v := by
  apply h.day.clear hx small near (k.2.1.mono (band_rate ..)) (k.1.mono (band_rate ..))
  rw [show coin.y = dawn from rfl, Hall.R,Hall.R,depth]
  rcases k.2.2 with a|a
  · exact .inl (div_le_div_of_nonneg_right (sub_le_sub_right a _) s_positive.le)
  · rw [← sub_div,sub_sub_sub_cancel_right]
    exact .inr (a.mono (band_rate ..))

theorem padded [FaceTheory] (v) : Avg.Wide Y.year.B0 (frost s v) := by
  intro x hx y hy
  have le : Wage.Wx Y ≤ Y.year.B0 := by eprice [Y.year.pos]
  have near := slice_disc (disc_anti le hy) v
  exact ⟨(FaceTheory.valid h.high.hi.ok _ window8).coldDisc _ two _ hx.1 near,
    (FaceTheory.valid h.high.wide.ok _ window9).coldDisc _ two _ hx.2 near⟩

theorem expires (v) (j : Year.Rank) (hj : j ≤ 8) : Wallet.expires dawn v j (frost s v) := by
  intro x hx
  have k : j < 6 ∨ j = 7 ∨ j = 6 ∨ j = 8 := (by decide : ∀ j : Year.Rank, j ≤ 8 → j < 6 ∨ j = 7 ∨ j = 6 ∨ j = 8) j hj
  rcases k with k|k|k
  · exact (h.plays.patrol v).wide_exp false _ k (capped.mono hx.2.1 window9.2)
  · exact h.high.hi.expires false v (.inl k) _ window8 _ two hx.1
  · exact h.high.wide.expires false v k _ window9 _ two hx.2

theorem dead [ListOK] (v u a) (ha : a ∈ grey.d.cells u) : Dead (grey.d.stave u a v) (frost s v) := by
  cases u
  case ahead => exact (absent rfl ha).elim
  obtain ⟨pole,ne⟩ := dawn_cells.mp ha
  have m := (pole_cells.mp pole).1
  rcases lt_or_ge a.rank 3 with lo|hi
  · exact h.globe.remote (fun _ hx =>
      (h.plays.depth (i := true) window8.2 hx.1.1).le) _ _ m lo
  · have r := relays_of_main m hi
    exact r.dead rfl (h.expires _ _ (Nat.le_of_lt_succ (r.hi.lt_of_ne ne)))

variable [Beacon] [Beacon.Top] [Pairs.Registry] [DawnProgram] [Matinee]

open Raw EE.Spot
section
variable [ListOK] [Stave.Theory] [CouponTheory] [FaceTheory]

theorem awake (hx : x ∈ frost s v) (near : x ∈ shell 0.38) : Price opening.goal (dawnS x) := by
  have w := h.padded v
  rw [← claim_nine]
  refine Matinee.awake le_rfl (.inl (h.upside hx.1.1 near).enters) (fun e => ?_)
    hx (year ▸ w) v (fun _ _ ha => h.paid.expired ha w (h.dead _ _ _ ha))
  apply Set.disjoint_left.mp ((h.plays.shore v).patch_zone .upper)
    (capped.mono hx.1.1 window8.2)
  unfold Wallet.patch Hall.R
  rw [depth]
  exact Matinee.ribbon e

variable [Morn.Ready] [Pilot]

theorem pilot (hx : x ∈ frost s v) (up : Upside x) :
    Price fare (Morn.lit x - dawnGroundK.kcr 0 dawnS x) := by
  rw [fare,year]
  apply Pilot.compare x up.lit up.shell
  intro _ y hy k
  have near : y ∈ shell 0.38 := le_trans hy.1 (by norm_num)
  exact h.awake (h.cone hx up.shell near k) near

variable [Forecast.Ready] [AlmanacTables] [AxK.Theory] [Shed.Start] [Ell.Respond] [DawnShow]

theorem chill_pilot (hx : x ∈ frost s v) (t) : Price fare (shaft t x - dawnMist x) := by
  unfold shaft
  by_cases near : |srad x - 3| ≤ 0.38
  · have up := h.upside hx.1.1 near
    rw [Sun.screenK.outer gap_pos up.gap,dawnMist,Ground.kmist]
    change Price _ (_ - (dawnVenueK x + _ • (_ - dawnVenueK x)))
    rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right]
    have q : Price 0 (Ground.kshutter (srad x)) :=
      Price.one.of_le (K.smoothTransition.nonneg _) (K.smoothTransition.le_one _)
    simpa using q.smul ((up.shed t).add (h.pilot hx up))
  · push Not at near
    rw [Sun.screenK.zero_out near.le,DawnShow.reel.agrees _ near.le,zero_smul,add_zero,sub_self]
    exact Price.zero

theorem edge (i v) : PriceOn (atSlice (s.score.chill i) v) highPay
    (dawnMist - slice (s.score.seed i) v) := by
  cases i
  · intro x _; simpa using ((h.tank v x).mono high_fare).neg
  · obtain ⟨t,e⟩ := h.sun v
    rw [h.chill,e]
    intro x hx
    simpa using ((h.chill_pilot hx t).mono high_fare).neg

end

/-! ## Site terms for both panels -/

variable [Morn.Ready] [Pilot] [Forecast.Ready] [AlmanacTables] [AxK.Theory] [Shed.Start]

omit [Pairs.Registry] [DawnProgram] [Matinee] in
theorem young (hx : x ∈ site s.score true v) :
    Price fare (slice (s.score.seed true) v x - Morn.lit x) := by
  have up := h.up hx
  obtain ⟨t,e⟩ := h.sun v
  rw [e,shaft,Sun.screenK.one gap_pos up.gap (h.radius hx),one_smul,add_sub_cancel]
  exact up.shed t

theorem price (i v) : PriceOn (site s.score i v) (2 * aisle)
    (dawnVenueK - slice (s.score.seed i) v) := by
  have paid := gentle_high.trans high_fare
  cases i <;> intro x hx
  · simpa using (((h.tank v x).mono paid).add ((Matinee.showing.close x).mono gentle_fee)).neg
  · simpa using (((h.young hx).mono paid).add (h.up hx).opening).neg

variable [T.Ridge] [T.Glide.Loop] [T.Bridge.Dawn] [Ell.Respond] [DawnShow]
  [Warden.LowTheory] [KerrK.Theory] [Pavilion]

theorem gauge (i v) : PriceOn (site s.score i v) ceiling
    (gap dawnMist (slice (s.score.seed i) v) reference) := by
  intro x hx
  -- Compare gauge for an auxiliary bed against the seed by
  -- pricing just metric values.
  have width : s.score.y.sweepWidth = aisle :=
    congrArg Year.sweepWidth h.toHearing.year
  have pad : disc aisle x ⊆ site s.score i v := width ▸ floorplan h.live.good hx
  have compare {m}
      (reg : Hol m (disc aisle x))
      (nice : ∀ y ∈ site s.score i v, Wholesome 1e-7 (m y))
      (close : ∀ y ∈ site s.score i v, Price fare (slice (s.score.seed i) v y - m y)) :
      Price ceiling (gap m (slice (s.score.seed i) v) reference x) := by
    have back : Tidy aisle x reference := h.background v ▸
      (tidy_kerr h.live.good.spin (sporty h.live.good hx)).mono aisle_pos.le
    have good : Tidy aisle x (slice (s.score.seed i) v) :=
      width ▸ (styled h.live.good i).tidy v x
    exact (disc_compare aisle_pos.le (back.cost good
      ⟨reg,fun _ hy => ⟨whole_pay (nice _ (pad hy)), whole_det (nice _ (pad hy))⟩⟩)
      (fun _ hy => by simpa using (close _ (pad hy)).neg)).2.2.1.mono travel

  cases i
  · exact compare (Matinee.showing.warm.toUniformZ.mono' warm_le |>.hol x)
      (fun y _ => restore (h.venue y) (Matinee.showing.standing.symm (v,y))
        ((Matinee.showing.close y).high entry_pos))
      (fun y _ => h.tank v y)
  · have up := h.up hx
    have k := compare
      ((Morn.Ready.lit_ok.hol x up.lit).mono (disc_anti opening_width))
      (fun y hy => restore (h.venue y) (Morn.Ready.lit_ok.symm y (h.up hy).lit)
        ((h.up hy).opening.high (mul_pos (by norm_num) aisle_pos)))
      (fun _ hy => h.young hy)
    have grey : Price ceiling (DeT.w dawnMist reference x - dawnGroundK.H x) :=
      (DawnShow.session.gauge _ (h.radius hx)).mono high_gauge
    rw [clears (h.height hx),sub_zero] at grey
    have free : DeT.w Morn.lit reference x = 0 := base ▸ Pilot.gauge _ up.lit
    simpa [gap,free,sub_eq_add_neg] using grey.add k

variable [ListOK] [Stave.Theory] [CouponTheory] [FaceTheory]

theorem terms : Terms s where
  toHearing := h.toHearing
  duel := h.duel
  background := h.background
  scale := h.scale
  pace := h.pace
  chamber := h.chamber
  holds i := by rw [h.exposure]; exact h.holds i
  price := h.price
  gauge := h.gauge
  edge := h.edge

end Opening

end

/-!
# Doorstep: Startup offer in a solver step

Tender the startup metric, optical plate and ink. Credential the
offer against *both* sides: it earns for the ordinary year
(`Welcome`) and can also enter renewal and comparison at high
rates. See ADS `rell`, `rattach`.
-/

section

open Ultra ZoomCalc Stage Relay Silo Station Pairs Marshal

variable [Request] [Design] [Forecast] [Block] [Bell] [Aperture] [Vista] [T.Glide.Early]
  [D.Geo.Widget] [Press] [T.Disk.Engine] [Inset] [Backdrop] [DawnStock] [Ell.KRespond]
  [Pen.Press] [Pen.Chief] [Keel] [Loom] [Grain]

/-- The offer triple at block zoom. -/
structure Act (g : Cloth K) (k : Ink) (bg : K → Cloth K) (bp : K → Plate K)
    (bf : K → Coat K KC) : Prop where
  matins : Matins g k
  arms : Arms g
  metric : bg = fun _ => g
  plate : bp = suite g k
  coat : bf = fun v => k v .now

abbrev On (bg : K → Cloth K) (bp : K → Plate K) (bf : K → Coat K KC) :=
  ∃ g k, Act g k bg bp bf

/-! ## Offering such a triple -/

abbrev Props [Zoom] :=
  (K → Cloth K) × (K → Plate K) × (K → Coat K KC)

def pick : Props := Classical.epsilon fun x => On x.1 x.2.1 x.2.2

open Classical in
def unpack [z : Zoom] : Props := if h : Block.zoom = z then h ▸ pick else Classical.ofNonempty

variable [Script] [Cast]

@[instance_reducible] def banner : Banner where
  g := unpack.1
  p := unpack.2.1
  f := unpack.2.2

variable [AlmanacTables]

attribute [local instance] Scenario.calendar

class Studio : Prop where
  works [Desk] [Desk.Compact] [Scenario] [Hand] :
    Scenario.lane = .main → (Calendar.slip 0).age = 0 → ∃ g k, Matins g k ∧ Arms g

class Revealed [Banner] : Prop where
  shows [Desk] [Desk.Compact] [Scenario] [Hand] :
    Scenario.lane = .main → (Calendar.slip 0).age = 0 → On Banner.g Banner.p Banner.f

attribute [local instance] banner in
theorem reveal [Studio] : Revealed where
  shows m a := by
    change On unpack.1 unpack.2.1 unpack.2.2
    rw [unpack,dite_eq_left rfl]
    obtain ⟨g,k,h,k'⟩ := Studio.works m a
    exact Classical.epsilon_spec (p := fun x : Props => On x.1 x.2.1 x.2.2)
      ⟨⟨_,_,_⟩,g,k,h,k',rfl,rfl,rfl⟩

/-! ## Era coordination -/

open Stage.Scenario
variable [RSky.Lamp] [NomNow]

section
variable [Desk] [Desk.Compact] [Scenario] [Hand]

structure Wake : Prop where
  current : current = dawn
  hall : hall = dawnHallK
  venue : venue = dawnVenueK
  year : Calendar.slip 0 = Y
  early : ¬Desk.Late

omit [D.Geo.Widget] [Press] [T.Disk.Engine] [Inset] [Backdrop] [DawnStock] [Ell.KRespond]
  [Pen.Press] [Pen.Chief] [Keel] [Loom] [Grain] in
theorem wake [Warden.Archive] [NowTheory] [FrontTheory]
    (m : lane = .main) (a : (Calendar.slip 0).age = 0) : Wake :=
  let e := Calendar.today.early (a ▸ by decide)
  ⟨NowTheory.current_dawn a m, FrontTheory.hall_dawn e m,
   FrontTheory.venue_dawn e m, (Calendar.dawn Calendar.today a).trans (congrArg Dawn.slip m), e⟩

end

/-! ## Buyer -/

variable [ListOK] [Warden.LowTheory] [Registry] [Beacon] [DawnProgram]
  [Matinee] [ElemTheory] [AxK.Theory] [Marshal.Theory] [Foyer.FrameTheory]
  [Plate.ShellTheory] [Stave.Theory] [CouponTheory] [Crew.Theory] [Room.Reservation]

section
variable [D.E.Size] [D.G.Maker] [D.G.Office] [Foyer.Seal] [Foyer.LinenTheory] [RawTheory]
  [Invoice.Guarantee] [OneTable] [Plate.Rules] [Plate.Theory]
  [T.Glide.Early.Safe] [T.Ridge] [T.Glide.Loop] [T.Bridge.Dawn] [ArcTheory]

theorem buy [Desk] [Desk.Compact] [Scenario] [Hand] (w : Wake) {bg bp bf} (t : On bg bp bf) :
    D.Tail.Buyer bg bp bf := by
  obtain ⟨g,k,m,_,rfl,rfl,rfl⟩ := t
  have tab := OneTable.annual
  rw [w.current] at tab
  exact {
    gross := by rw [w.year,w.hall,w.venue]; exact m.gross
    price := by rw [w.year,w.venue]; exact fun _ x => (m.close x).mono price_le_entry
    plate := by rw [w.year,w.hall]; exact m.stock.clad
    debut := by rw [w.year,w.hall]; exact m.stock.debut rfl _ _
    no_phase := fun _ => rfl
    coat := by rw [w.current]; exact m.ink.clasp
    drive := by rw [w.current]; exact m.ink.drive

    blank := fun _ _ _ h => by_contra fun ne => by
      rw [(m.ink.rank ne).2.1] at h
      exact (by decide : ¬_) h
    upper := by
      unfold D.Tail.Passes
      rw [w.year,w.hall,w.current]
      exact fun _ j _ b s => m.upper tab b s j
    inlet := by
      unfold D.Tail.Passes
      rw [w.year,w.hall,w.current]
      exact fun _ _ b _ s => m.inlet tab b s
    gold := by
      unfold D.Tail.Passes
      rw [w.year,w.hall,w.current]
      exact fun _ _ b l s => m.jackpot tab b s l
    axial := by rw [w.year,w.hall]; exact fun _ _ _ _ l => m.axis l _
    wx := by rw [w.year,w.hall]; exact fun _ q d b l h e => m.wx q d b l h e _ }

theorem welcome [Warden.Archive] [NowTheory] [FrontTheory] [Banner] [Revealed] : Welcome where
  buyer := by
    intro z _ _ _ _ m a
    have := Calendar.zoom (Calendar.today.early (a ▸ by decide))
    subst z
    exact buy (wake m a) (Revealed.shows m a)

end

/-! ## Passing to the actual tray -/

variable [TrayBed] [TrayPlate] [Banner] [Revealed]

structure Link [Desk] [Desk.Compact] [Scenario] [Hand] : Prop where
  metric (v x) : spill x → TrayBed.g v x = Banner.g v x
  phase (v z) : z ∈ Plate.slit → spill z.1 → (TrayPlate.p v).S z = (Banner.p v).S z
  graph (v z) : z ∈ Plate.band → spill z.1 → (TrayPlate.p v).H z = (Banner.p v).H z

class Walkway : Prop where
  links [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → (Calendar.slip 0).age = 0 → Link

variable [Walkway] [Harbor.Morn] [Pilot]
open Harbor (Morn Shed)

/-! ## Stationary comparison for the sky -/

/-- Reference energy in the high band at startup. -/
class Fires : Prop where
  fuel [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → (Calendar.slip 0).age = 0 →
      (Calendar.slip 0).x * c 136 ≤ Morn.toll ∧ ∃ d, Anchor d

omit [Room.Reservation]
variable [Warden.Archive] [NowTheory] [FrontTheory]

omit [ListOK] [Stave.Theory] [CouponTheory] [Crew.Theory] in
theorem fires : Fires where
  fuel main age := by
    have w := wake main age
    obtain ⟨g,k,t,_,_,plate,_⟩ := Revealed.shows main age
    have b := t.bill.ambient
    refine ⟨?_,grey.roll,{
      joint := t.stock.ambient.joint.mono (by
        rw [Palace.width,w.year]; eprice [Y.year.pos])
      axial := fun z hz => t.stock.axialD _ _ (Plate.band_subset_slit hz)
      hours u v := b.clear.hours (b.hours (t.grey_time ..) rfl)
      tray := ?tray
      early := ?_ }⟩
    · rw [Pilot.toll,w.year,← year]
      eprice [Y.year.pos]
    case tray =>
      intro v z hz hs off
      rw [(Walkway.links main age).graph v z hz hs,plate]
      rw [w.hall] at off
      exact Lantern.dawn_off off _
    rw [w.hall,w.year]
    intro z hz r
    have near : z.1 ∈ shell 0.38 := by
      have lo : 0 ≤ AxK.srad z.1 - 3 :=
        (mul_nonneg (by norm_num) t.house.s_pos.le).trans ((le_div_iff₀ t.house.s_pos).mp r.1)
      rw [show z.1 ∈ shell 0.38 ↔ |AxK.srad z.1 - 3| ≤ _ from Iff.rfl, abs_of_nonneg lo]
      exact ((div_le_iff₀ t.house.s_pos).mp r.2).trans (by linarith! only [t.s])

    have good := t.venue z.1
    have fund : Y.x * c 135 ≤ Y.year.crewFund := by eprice [Y.year.pos]
    have also : Y.x * c 135 ≤ CapStage.entry := by rw [CapStage.entry, ← year]; eprice [Y.year.pos]
    rw [Pilot.early near]
    refine (((b.clear.film.frame 0).price_read hz).mono fund).sub_trans
      ((health (restore good good.symm (by rw [sub_self]; exact High.zero))).root_lip
        (b.healthy (0,z.1)) hz ?_)
    rw [grey_open.patched]
    exact (Matinee.showing.close _).mono also

/-! ## Opening night -/

variable [Peaks] [Facia] [Shed] [Shade]

/-- On the first night of the stage solver: supply terms (via opening)
for the solo run. -/
class Nightfall : Prop where
  opens [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → (Calendar.slip 0).age = 0 →
    ∀ g k, Matins g k → Front ∧ Opening introRun

variable [Beacon.Top] [Morn.Ready] [Forecast.Ready] [Shed.Start] [T.Ridge]
  [T.Glide.Loop] [T.Bridge.Dawn] [Ell.Respond] [DawnShow] [KerrK.Theory]
  [Radial.Pavilion] [Zones.FaceTheory] [Cal.ZoomTheory] [ArcTheory]
  [Rotate.GlassTheory] [RawTheory] [Sweep.Theory] [Nightfall]

omit [Warden.Archive] [NowTheory] [FrontTheory] in
theorem audition : Audition where
  clear := by
    intro z _ _ _ _ m a
    have := Calendar.zoom (Calendar.today.early (a ▸ by decide))
    subst z
    intro i v
    obtain ⟨g,k,n,b,mb,p,_⟩ := Revealed.shows m a
    obtain ⟨f,o⟩ := Nightfall.opens m a g k n
    have t := o.terms
    have h := t.toHearing.heard n t.duel (t.bid n b i v)
    have l := Walkway.links m a
    have rate : 4 * Fare.pay (Calendar.slip 0) ≤ 12 * introRun.score.y.farPay :=
      mul_le_mul_of_nonneg_right (by norm_num) (Sweep.fees introRun.score.y).pay_pos.le
    have here {x} (ne : mask i x ≠ 0) : x ∈ introRun.scope i v :=
      introRun.here (by norm_num) (f.charted v ne)
    have out {x} (ne : mask i x ≠ 0) : spill x :=
      sep.trans (f.plays.depth (by norm_num) (f.selected ne v)).le
    exact {
      bed := fun x ne => by rw [l.metric _ _ (out ne),mb]; exact (h.bed _ (here ne)).mono rate
      graph := fun z hz ne _ => by
        rw [l.graph _ _ hz (out ne),p]
        exact (h.lamp _ hz (here ne)).mono rate
      vacant := fun z ne hz => by rw [l.phase _ _ hz (out ne),p]; rfl }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.Palace.Morning.banner
  SmoothBranching.ADS.Ext.Room.Palace.Morning.reveal
  SmoothBranching.ADS.Ext.Room.Palace.Morning.welcome
  SmoothBranching.ADS.Ext.Room.Palace.Morning.fires
  SmoothBranching.ADS.Ext.Room.Palace.Morning.audition

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace.Morning
