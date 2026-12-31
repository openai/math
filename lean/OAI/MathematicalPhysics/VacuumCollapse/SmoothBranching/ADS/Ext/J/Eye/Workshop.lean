module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerEyeEra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Venue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Verification of the optical workspace (station Era)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Eye

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc

open D Ultra T.Glide Ext.Stage Stage.Scenario Silo
attribute [local instance] Scenario.calendar

/-! ## Through the backdrop

The variations for testing the backdrop at the junction station
are paid at `ny 0.4`. We'll use the gap criterion for very slow
variation; it's more than slow enough on our probe disc, even
after converting to pocket coordinates.
-/

section
variable [Zoom]

private theorem unpocketArc (b : Ann K) {u : K → K4} (h : Arc u) :
    Arc (fun t => b.unpocket (u t)) := by
  simp only [Ann.unpocket, Ann.x, div_eq_mul_inv]
  refine arc_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact ((h.apply 0).mul (.const _)).mul (.const _)
  · exact ((h.apply 1).mul (.const _)).mul (.const _)
  · exact (Arc.const _).mul ((h.apply 2).sub (.const _))
  · exact (h.apply 3).mul (.const _)

private theorem unpocketHigh {b : Ann K} {w p} (a : b.Regular w) {x y}
    (h : High p (x-y)) :
    High (p-2*w) (b.unpocket x - b.unpocket y) := by
  have unit : Price (-(2*w)) b.pocketUnit⁻¹ := by
    rw [Spine.pocketUnit, inv_div, div_eq_mul_inv, two_mul, neg_add]
    exact a.a.val.mul a.len.inv
  have three : ExactPrice 0 (3:K) := by
    simpa only [map_ofNat] using ExactPrice.real (c := 3) (by norm_num)
  have red : Price 0 b.red⁻¹ := by
    rw [a.red]
    simpa only [zero_div, neg_zero] using (three.sqrt (by norm_num)).inv.price
  have dif i : High p (x i - y i) := h.apply i
  simp only [Ann.unpocket, Ann.x, div_eq_mul_inv]
  refine high_pi_iff.mpr fun i => ?_
  fin_cases i
  · have t := ((dif 0).mul_price red).mul_price unit
    rw [sub_mul, sub_mul, add_zero] at t
    exact t
  · have t := ((dif 1).mul_price three.price).mul_price unit
    rw [sub_mul, sub_mul, add_zero] at t
    exact t
  · have t := a.a.val.mul_high (dif 2)
    rw [← sub_sub_sub_cancel_right _ _ b.pdag, mul_sub] at t
    exact t.mono (by linarith only [a.width])
  · have t := (dif 3).mul_price a.a.val
    rw [sub_mul] at t
    exact t.mono (by linarith only [a.width])

variable [Request] [Design] [Forecast] {s : Loom}

private theorem dimRange (z : Slip) {x}
    (gap : 2 * Clip.span z < s.topVal)
    (h : 0.86 * s.front ≤ x ∧ x ≤ mon s.topVal) : Clip.InRange z x := by
  have small : mon s.topVal < z.dial.Ldiam :=
    Forge.beat (Clip.ld_pos z) (Clip.ld_price z).low ((ExactPrice.mon _).price.high gap)
  intro r hr
  have l : K.real (-0.3-r) ≤ 0 :=
    (K.real_strictMono.monotone (show -0.3-r ≤ 0 by linarith only [hr])).trans (map_zero _).le
  have k : 1 ≤ K.real (2+r) :=
    (map_one _).ge.trans (K.real_strictMono.monotone (by linarith only [hr]))
  exact ⟨(mul_nonpos_of_nonpos_of_nonneg l (Clip.ld_pos z).le).trans
    (s.bottom_pos.le.trans h.1), h.2.trans (small.le.trans (le_mul_of_one_le_left
      (Clip.ld_pos z).le k))⟩

private theorem lightHere [RoomTheory] {z : Slip} {back} (g : s.Square)
    (eye : Clip.Eye s.ann z back)
    (gap : 2 * Clip.span z < s.topVal)
    (pit : Clip.pit z < s.fy s.w)
    (ζ : Clip.ζ z < s.fy s.w) :
    s.Light back where
  still x hx _ hf a p hp := by
    apply eye.still hf _ hp.ne_zero
    obtain ⟨q,hq,rfl⟩ := Door.exists_pocket g.ann (g.tube hx)
    refine ⟨q,?_,rfl⟩
    change Clip.InRange z (q 2)
    rw [← Door.level_chart g.ann hq]
    exact dimRange z gap hx
  glow {y} h u p hu hp close pe paid f hf := by
    let x := s.ann.x (y 2)
    have x₁ : s.xJ ≤ 2*x := by linarith only [abs_le.mp h,g.x_pos]
    have xx : Clip.X z x ≤ s.fy s.w :=
      g.x_price.price_iff.mp <| Price.of_le
        (by simpa only [zero_add] using (Price.ofNat 2).mul (Clip.price_X z x)) g.x_pos.le x₁
    have cash : 4 * s.fy s.w ≤ s.ny 0.4 - 2*s.seam := by eprice [s.weight_pos]
    have cash' : 4 * s.fy s.w ≤ s.ny 0.4 := by eprice [s.weight_pos]
    have plus : 0 < s.fy s.w := by eprice [s.weight_pos]
    have bar : Clip.span z < s.fy s.w :=
      (lt_div_iff₀' (by norm_num)).mpr gap |>.trans (by eprice [s.weight_pos])
    let b := fun t => s.ann.unpocket (u t)
    have n (t) (ht : t ∈ delta) :
        High (4 * s.fy s.w) (b t - s.ann.unpocket y) :=
      (unpocketHigh g.ann (mem_disc.mp (close t ht))).mono cash
    have h' (t) (ht : t ∈ delta) : High (4 * s.fy s.w) (b t - b 0) :=
      (n t ht).sub_trans (n 0 zero_mem_delta).sub_symm
    have ray : Clip.Ray z x 0 b p := {
      obs := unpocketArc s.ann hu
      mom := hp
      depth := dimRange z gap (g.within h)
      ht := fun t ht => (h' t ht).mono (by linarith only [pit])
      hx := fun t ht => ((n t ht).apply 2).mono (by linarith only [xx,ζ,plus])
      hy := fun t ht => ((h' t ht).apply 3).mono (by linarith only [bar,ζ,plus])
      pe := pe
      hp := fun t ht => (paid t ht).mono (by linarith only [cash',pit])
    }
    have calm : Clip.AGap s.ann z x 0 b p :=
      .inl (fun t ht => ⟨(h' t ht).mono (by linarith only [xx]),
        (paid t ht).mono (by linarith only [cash',xx])⟩)
    simpa only [Ann.pocketChart, Function.comp_apply, b, g.ann.pocket_unpocket]
      using eye.arc hf ray calm (fun _ => 0)

end

/-! ## Funding -/

section
variable [Request] [Design] [Forecast] [Zoom]

local notation "p" r:max => Ride.param r

private structure Costs (r : Purse) : Prop where
  span : 2 * Clip.span r.z < (p r).fy (0.324 * (p r).w)
  pit : Clip.pit r.z < (p r).fy (p r).w
  floor : Clip.ζ r.z < (p r).fy (p r).w
  coef : r.z.dialPrices.χ ≤ brass r
  gain : tab r 233 ≤ Studio.gain r.z.year 0
  cap : r.active.cap ≤ r.y.page.v 241.28
  rear : r.At (mon (rearCost r))

private theorem costs (r : Purse) (e : Menu.Next r.y.page r.z.page)
    (depth : r.active.cap = r.z.year.depth)
    (old : r.z.oldPage = r.y.page) (y : r.z.x = r.y.f)
    (dial : r.z.dialPrices = r.y.nextDialPrices) :
    Costs r := by
  have m : (p r).m = r.y.page := rfl
  have t : (p r).weight = r.y.f := rfl
  have b : Clip.span r.z = r.y.f * db r.y.page := by rw [Clip.span, dial]; rfl
  constructor
  · rw [b, Params.fy, Params.w, Params.v, m, t]
    eprice [r.y.pos]
  · have i : Clip.pit r.z = Depth.pitch r.y.x := by rw [Clip.pit, dial]; rfl
    rw [i, Params.fy, Params.w, Params.v, m, t]
    eprice [r.y.pos]
  · rw [Clip.ζ, old, y, Params.fy, Params.w, Params.v, m, t]
    eprice [r.y.pos]
  · rw [dial, brass, y]
    change r.y.f * Dial.buffer r.y.page ≤ _
    eprice [r.y.pos]
  · change r.z.x * _ ≤ 0.99 * ((r.z.f * r.z.page.v 234.5 * (10^32)^0) / 10^14)
    refine le_trans (b := r.z.x * r.z.page.v 233) ?_ ?_
    · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (e.le _)) r.z.pos.le
    · rw [pow_zero]
      eprice [r.z.pos]
  · rw [depth]
    exact (e.small 241.25).trans (by eprice [])
  · constructor
    · refine Fuzzy.of_le (Forge.beat (mon_pos _) (ExactPrice.mon _).low ?_).le
      have h : ExactPrice r.z.dialPrices.a r.z.dial.a := ExactPrice.mon _
      apply ((Price.ofNat 3).mul h.price).high
      rw [rearCost, Params.fy, Params.w, Params.v, m, t, dial]
      change _ < 0 + Depth.lip r.y.f
      eprice [r.y.pos]
    · have j : ExactPrice 0 (1e-7 : K) := by
        rw [show (1e-7 : K) = K.real 1e-7 by
          simpa only [NNRat.cast_ofScientific] using (map_nnratCast K.real 1e-7).symm]
        exact ExactPrice.real (by norm_num)
      refine Fuzzy.of_le (Forge.beat (mul_pos (by norm_num) (Clip.ld_pos _))
        (j.mul (Clip.ld_price _)).low ((ExactPrice.mon _).price.high ?_)).le
      rw [rearCost, Params.fy, Params.w, Params.v, m, t, b]
      eprice [r.y.pos]

end

/-! ## Specialize cabinet Hamiltonian -/

section
variable [Request] [Design] [Forecast] [Zoom]
  {r : Purse} {v : r.active.View} {drive : Set r.active.Stamp}
  {w : Wind r.active} {c : Cadence} {t : ℝ}

private abbrev roof (v : r.active.View) (w : Wind r.active) (c : Cadence) : Ham :=
  fun a z => (v.H1 (w.take (c.project a)) z).re

private theorem rim (y : Year) {z : RayPt}
    (hz : ExactPrice 0 z.2) : z ∈ Studio.rim y :=
  ⟨hz.price.mono (by eprice [y.pos]), hz.low.mono (by eprice [y.pos])⟩

variable [RawTheory] (ok : r.Valid) (ready : r.Ready t c w)
include ok ready

private theorem tintRoof (halo : v.Halo r.z.year 0 drive)
    (b : Ledger) (own : b.Owns w c.project r.active.cap) :
    Tint v.back c.project b r.active.cap (roof v w c) := by
  have color := halo.color_H1
    (own.deck c.mild le_rfl halo.cap_pos)
    (own.script halo.toSpecs le_rfl (ready.scene ok))
    (Q := b (tick r.active.cap)) (fun _ thin _ h => own.raise thin.1 le_rfl h)
  intro p
  obtain ⟨g,hg,fee⟩ := color.approx p
  refine ⟨g,hg,fun a z hz => ?_⟩
  have h := ready.charged ok a
  have real {u : KC} (hu : (starRingEnd KC) u = u) : KC.ofK u.re = u := by
    ext
    · rw [KC.ofK_re]
    · rw [KC.ofK_im]
      exact (neg_eq_self.mp ((KC.conj_im u).symm.trans (congrArg KC.im hu))).symm
  have e := real (halo.pair_H1 h.fine h.fine h.pair (rim _ hz))
  unfold roof
  rw [e]
  exact fee ((),a) z (rim _ hz)

open scoped Matrix

private theorem sweep (a b z) (hz : ExactPrice 0 z.2)
    (h : v.Rotates r.z.year) (vac : r.active.Rotates) :
    roof v w c (still a+b) z = roof v w c b (a.turn.pos z.1, a.turn.m *ᵥ z.2) := by
  have f := (ready.charged ok (still a+b)).fine
  unfold roof
  rw [Cadence.project_add, Cadence.project_still] at f ⊢
  exact congrArg KC.re <| ((h _ _).single (vac _ _) f (ready.charged ok b).fine
    (w.metric_turn _ _) (w.program_turn _ _)).H1 (rim _ hz)

private theorem chiming {d} (beat : D.Beat c r.y.time r.h.mz d)
    (h : v.Repeats r.z.year d) (vac : r.active.Repeats d)
    (a z) (hz : ExactPrice 0 z.2) :
    roof v w c (d+a) z = roof v w c a z := by
  have f := (ready.charged ok (d+a)).fine
  unfold roof
  rw [Cadence.project_add, beat.project] at f ⊢
  have g := ready.beats d beat a
  have e := ((h _).single (vac _) f (ready.charged ok a).fine
    (by rw [g.1, Rotate.Iso.pull_ident])
    (fun _ _ => by rw [g.2, Rotate.Iso.pos_ident])).H1 (rim _ hz)
  rw [Rotate.Iso.pos_ident, Rotate.Iso.m_ident, Matrix.one_mulVec] at e
  exact congrArg KC.re e

private theorem flies [Warden.LowTheory] [Foyer.FrameTheory] [Plate.ShellTheory]
    (reg : r.h.ann.Regular (brass r))
    (halo : v.Halo r.z.year 0 drive)
    (turn : r.active.Rotates)
    (turnView : v.Rotates r.z.year)
    (period : ∀ {d}, D.Beat c r.y.time r.h.mz d → r.active.Repeats d)
    (periodView : ∀ {d}, D.Beat c r.y.time r.h.mz d → v.Repeats r.z.year d)
    (money : tab r 233 ≤ Studio.gain r.z.year 0)
    (frame : ∀ a, Prize.Frame (r.width 195) (Studio.gain r.z.year 0)
      (bed r w (c.project a)) (roof v w c a))
    (graph : r.graph .surrogate w = Prize.read (bed r w (c.project 0)) (roof v w c 0)) :
    Flight r w c v.back (roof v w c) where
  regular := reg.toRegular
  healthy a := (frame a).healthy
  paid a z hz := ((frame a).price _ hz).mono money
  liftsOn := ((halo.joint_H1 (ready.scene ok) c.mild ()).lifts.re.mono
    (fun _ hz => rim _ hz))
  angles a := (frame a).hol
  roof a z hz :=
    ⟨_, (frame a).zero (unit_exact hz), ((frame a).price_read (unit_exact hz)).mono money,
      fun e => by rw [e,graph]⟩
  turns a b z hz := sweep ok ready a b z hz turnView turn
  repeats h := chiming ok ready h (periodView h) (period h)
  tint := tintRoof ok ready halo
  backdrop q h a z hz := (halo.backdrop q h).hol _ (rim _ hz)

end

variable [Request] [Design] [Forecast] [Block]
variable [Relay.Press] [T.Disk.Engine] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Geo.Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
variable [Script] [Cast] [NomNext]

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

local notation "Y" => Calendar.slip 0
local notation "Z" => Calendar.slip 1
local notation "R" => Clip.purse

/-! ## Calendar readings and license docket -/

private theorem forgeHere [Forecast.Ready] [Early] [FrontTheory]
    [Ray.Rule] [T.Ray.Rule] [Plate.Rules] [Plate.Spec]
    (reg : hall.ann.Regular (brass R))
    (ridge : ∀ x, hall.ann.Near (hall.ann.pitch x) → |hall.R x - 0.005| ≤ 0.00001) :
    Forge R Plate.Rules.island Plate.day1 := by
  have tie : (Y).f = (Z).x := Calendar.f_eq 0
  have c := FrontTheory.conditions
  have m := c.margin Calendar.today.next
  have h := FrontTheory.link
  have t := Calendar.timing Calendar.today
  have cost := Calendar.x_ge Calendar.today
  refine {
    stride := tie
    next := Desk.menu_next 0
    regular := reg
    mz_pos := c.coins.mz.pos
    mz := ?_
    mz_int := c.coins.mz_int
    merged_pos := t.merged_pos
    merged := t.merged_price.mono (Y).fineFee_pos.le
    reef := ?_
    size := ?_
    main := ?_
    X_pos := m.X_pos
    X := m.X_exact
    diam := Clip.ld_pos Z
    hall := h.ann
    read_d := h.d
    read_lane := h.lane
    read_mz := h.mz
    read_X := (Calendar.link 1).X
    roll := ⟨(Calendar.raw 0).time.merged,
      (Calendar.link 0).time.merged,Calendar.roll_raw Calendar.today⟩
    mint := ?_
  }
  · have u : Calendar.dw * s 400 * 1.5 ≤ (Y).x :=
      le_trans (by
        cases Calendar.lane <;> dsimp only [Lane.startWt] <;> eprice [Calendar.dw_nonneg]) cost
    have k : (Y).x ≤ -((Z).x * -(↑((Y).page.v 231) : ℝ)⁻¹) := by
      rw [← tie]; eprice [(Y).pos]
    apply c.coins.mz.price.mono
    split
    · exact neg_nonneg.mp ((Y).pos.le.trans k)
    · simpa only [neg_neg] using! neg_le_neg (u.trans k)
  · intro x quiet
    exact (show Plate.Reef hall x by
      have i := abs_le.mp (ridge x (reg.quiet_near quiet))
      constructor <;> linarith only [i])
  · have e := c.d_le_eta.trans m.eta_tiny
    exact (pow_le_of_le_one c.coins.d.pos.le (e.trans (by norm_num))
      (s_pos (q := 350) (by decide)).ne').trans (e.trans (by norm_num))
  · intro lane
    change Calendar.lane = .main at lane
    rw [lane, Lane.startWt] at cost
    refine ⟨(c.coins.d.pow _).pos, (c.coins.d.pow _).low.mono ?_⟩
    have d : Calendar.dw * s 640 ≤ (Y).x :=
      le_trans (by eprice [Calendar.dw_nonneg]) cost
    change _ ≤ (Z).x * (↑((Y).page.v 234) : ℝ)⁻¹
    rw [← tie]
    exact d.trans (by eprice [(Y).pos])
  · rw [Plate.Spec.island]
    exact .of_forall fun [_] u _ lo hi lic => ⟨u,lic,lo,hi,rfl⟩

/-! ## Workspace and providers -/

private theorem cashHere : Costs R := by
  have step : (Z).x = (Y).f := (Calendar.f_eq 0).symm
  refine costs R (Desk.menu_next 0) rfl rfl step
    ((Y).dialPrices_step Z ?_ rfl rfl step)
  have h : (Z).age.val = _ := Calendar.today.age_next
  intro e
  rw [e] at h
  omega

private theorem shopHere [Clip.Valid] [Ray.Rule] [RoomTheory] [Plate.Rules]
    (ok : (R).Valid)
    (forge : Forge R Plate.Rules.island Plate.day1)
    (mission : Mission R (Clip.cabinet true).back) :
    Shop R Plate.Rules.island Plate.day1 (Clip.cabinet true).back where
  valid := ok
  forge := forge
  mission := mission
  rear := cashHere.rear
  cap := cashHere.cap
  light _ _ _ g := lightHere g (Clip.Valid.eye true) cashHere.span cashHere.pit cashHere.floor

private theorem regular [WalletTheory] :
    (R).h.ann.Regular (brass R) := WalletTheory.regular.mono cashHere.coef

end

theorem forgeTheory [Forecast.Ready] [Early] [FrontTheory] [T.Fill.Entry]
    [Ray.Rule] [T.Ray.Rule] [Plate.Rules] [Plate.Spec] [WalletTheory] :
    ForgeTheory where
  forge := forgeHere regular T.Fill.Entry.holds.reef

theorem energyTheory [Clip.Valid] [WalletTheory] [RawTheory]
    [Warden.LowTheory] [Foyer.FrameTheory] [Plate.ShellTheory] :
    EnergyTheory where
  flight ready := flies WalletTheory.valid ready regular
    WalletTheory.shines.halo (Clip.Valid.rotates _)
    (WalletTheory.rotatesView _) (WalletTheory.period _) (WalletTheory.periodView _)
    cashHere.gain (fun a => WalletTheory.shines.frame (ready.charged WalletTheory.valid a)
      .surrogate) (by unfold roof; rw [Cadence.project_zero]; rfl)

theorem eyeTheory [WalletTheory] [Clip.Valid] [Ray.Rule] [RoomTheory] [Plate.Rules]
    [EnergyTheory] [ForgeTheory] [RawTheory] [HullTheory] [Warden.LowTheory]
    [IntegrationTheory] [ArcTheory] [ElemTheory]
    [Plate.Theory] [Plate.GraftTheory] [Plate.PrecomposeTheory]
    [PlaneTheory] [Ray.JunctionTheory] :
    EyeTheory where
  weld := (shopHere WalletTheory.valid ForgeTheory.forge
    (fun _ _ _ k => ⟨_,EnergyTheory.flight k⟩)).weld

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.J.Eye.forgeTheory
  SmoothBranching.ADS.Ext.J.Eye.energyTheory
  SmoothBranching.ADS.Ext.J.Eye.eyeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Eye
