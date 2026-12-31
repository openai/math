module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Docket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Guarantee
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.TallMeter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra

/-!
# Authorizing emission

Checks of prices and conditions in the house for ADS demit. The annual
calculations include next year's room because that's the studio we're
running. We get annual metadata and small geometric costs from placement
and the calendar, and use recovery and earnings from the purse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open scoped XPay

open ZoomCalc T.Glide

open Ultra Stage Calendar
open scoped Matrix

/-! ## Frequency coefficient and unit -/

namespace Chance

variable [Request] [Design] [Forecast] [Zoom] (c : Chance)

private theorem check_copay
    (reg : c.b.Regular (geo c.y))
    (hm : 0 < c.mz) (pm : Price (-(geo c.y)) c.mz)
    (e : c.G = copay c.y c.b c.mz) :
    IntK c.G ∧
      mon (-c.ω) ≤ c.G * c.mz * c.b.cu c.b.pdag ∧
      c.G * c.mz * c.b.cu c.b.pdag ≤ 2 * mon (-c.ω) := by
  have wide : c.b.Wide c.b.pdag := by
    unfold Spine.Wide
    linarith only [reg.pdag, reg.quiet_small, reg.near_small, reg.wide.pos]
  have l := (reg.ℓ_pos wide).1
  have pos : 0 < c.b.ℓ c.b.pdag := by linarith only [l]
  have lo : Low 0 (c.b.ℓ c.b.pdag) :=
    Fuzzy.low (.of_le l.le) (by norm_num) (by zprice [])
  let step := c.mz * c.b.cu c.b.pdag
  have hp : 0 < step := mul_pos hm (div_pos reg.vz.pos pos)
  have hs : step ≤ mon (-c.ω) := by
    unfold step Spine.cu
    have : -c.ω < -(geo c.y) + -(geo c.y) := by xpay c.y.pos []
    zprice +sign [pm, reg.vz.val, lo, this]
  rw [e, mul_assoc]
  exact ⟨(IntK.floor _).add .one,
    ((div_lt_iff₀ hp).mp (K.lt_floor_add_one _)).le, by
      change ((mon (-c.ω) / step).floor + 1) * step ≤ _
      rw [add_mul, two_mul (mon (-c.ω)), one_mul]
      exact add_le_add ((le_div_iff₀ hp).mp (K.floor_le _)) hs⟩

/-- Prices and size of the goal relative to junction depth and both
L-slab endpoints. -/
private theorem check_goal (g : K) (s : Spot K) (h : s.Placed c.b c.m c.f)
    (e : g = 0.8 * c.b.x s.pJ) :
    Price c.ω g ∧ g ≤ 0.01 * c.emit.width ∧
      3 * c.d.a ≤ g ∧ g ≤ 1e-7*c.d.Ldiam := by
  let p := c.f * Spot.w c.m
  have cmp : 2*c.db < c.ω ∧ c.ω < p ∧ p < c.f * 10 := by
    unfold p Spot.w
    xpay c.y.pos []
  have lo : 0.4 * mon p ≤ g := by
    unfold p
    linarith only [e, h.x_lo]
  have gp : 0 ≤ g := (mul_pos (by norm_num) (mon_pos p)).le.trans lo
  have w : Price p g := by
    have : Price p (2*mon p) := by zprice []
    apply this.of_le gp
    unfold p
    linarith only [e, h.x_hi, gp]
  refine ⟨w.mono cmp.2.1.le, ?_, le_trans ?_ lo, ?_⟩
  · have ep : ExactPrice (c.ω*0.272) c.emit.width := c.emit.width_exact
    zprice +sign [w, ep, cmp.2.1, c.ω_pos, c.emit.width_pos]
  · zprice +sign [c.a_exact, cmp.2.2]
  · zprice +sign [w, c.L_exact, c.L_pos, cmp.1, cmp.2.1]

end Chance

/-! ## Take the stationary metric from the active continuation lease -/

namespace Pict.House

open J.Anchor Rotate
open scoped ComplexConjugate

section

variable [Zoom]

private abbrev dye (g : Metric) : MF :=
  fun X => (g X).map KC.ofK

private theorem dye_turn {g : Metric} (a : Sky) (X : K4)
    (axial : AxK.ToricAt g X) (clock : AxK.StationaryAt g (AxK.rot (a 1) X)) :
    a.turn.pull (dye g) X = dye g X := by
  have s : a.turn.pos X = AxK.shiftT (a 0) (AxK.rot (a 1) X) := by
    rw [Sky.turn, Iso.pos_az]
    funext i; fin_cases i <;> rfl
  suffices e : dye g (a.turn.pos X) = a.turn.mat (dye g X) by
    rw [Iso.pull, e, Iso.unmat_mat]
  have m : AxK.rotM (a 1) = a.turn.m := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [s, dye, clock, axial.axial, m]
  let u : RM →+* KM := (algebraMap K KC).mapMatrix
  change u (_ * _ * _) = _
  rw [map_mul, map_mul]
  rfl

private theorem density_zero {g : MF} {X : K4} {Λ : KC}
    (m : (g X).IsSymm) (e : EE.Spot.ricci g X = Λ • g X) :
    Raw.E Λ g X = 0 := by
  change _ • ((g X)⁻¹ * EE.Spot.einstein Λ g X * (g X)⁻¹) = 0
  by_cases u : IsUnit (g X).det
  · have h : EE.IsMetric (g X) := ⟨m, u⟩
    have z : EE.Spot.einstein Λ g X = 0 :=
      (h.einstein_zero_iff (Fintype.card_fin 4) ..).mpr e
    rw [z, mul_zero, zero_mul, smul_zero]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ u, mul_zero, smul_zero]

private theorem dye_vac [Cal.ZoomTheory] {g : Metric} {w U lam}
    (h : Patch w U lam g) {X} (hX : X ∈ U) :
    Raw.E (lam : KC) (dye g) X = 0 := by
  apply density_zero ((h.symm X hX).map KC.ofK)
  have n : Cal.niceM g X := Cal.niceM_zoom.mpr ⟨w, h.rate.hol X hX⟩
  change EE.Spot.ricci (fun Y => (g Y).map (algebraMap K KC)) X = _
  rw [(EE.Spot.scalarMap_algebraMap K KC).ricci_map n, h.vac X hX]
  exact Matrix.ext fun i j => KC.ofK_mul _ _

private theorem dye_rate {g : Metric} {V U : Set K4} {w : ℝ}
    (h : Rate w V g) (sub : U ⊆ V) : Rate w U (dye g) where
  lifts := .matrix fun i j => ((h.lifts.mono sub).entry i j).ofK
  hol X hX := by
    change Hol (fun Y i j => KC.ofK (g Y i j)) _
    have z : Hol (fun Y i j => g Y i j) _ := h.hol X (sub hX)
    exact hol_pi_iff.mpr fun i => hol_pi_iff.mpr fun j =>
      ((z.apply i).apply j).linear (Algebra.linearMap K KC)
  val X hX y hy i j := (h.val X (sub hX) y hy i j).ofK

end

variable [Request] [Design] [Forecast] [Zoom] (b : House)
include b

private theorem reach_ok :
    b.ground ⊆ reach b.h.ann (outWidth b.y.year.junction) := by
  have pay : outWidth b.y.year.junction ≤ b.track := by
    change b.c.f * (b.c.m.v 241 : ℝ)⁻¹ ≤ _
    xpay b.c.y.pos []
  exact fun _ h => High.mono h pay

private theorem rot_ok (v : b.c.Valid) {X} (hX : X ∈ b.ground) (z : K) :
    AxK.rot z X ∈ b.ground := by
  change High b.track (b.h.ann.a * (b.c.b.pitch _ - _))
  rw [v.regular.pitch_rot]
  exact hX

private theorem check_ga_rate {g} (h : Charged b.y.year.junction b.h.ann b.h.lam g) :
    Rate b.track b.ground (dye g) :=
  (dye_rate h.rate b.reach_ok).mono (by
    change b.c.f * (b.c.m.v 241 : ℝ)⁻¹ ≤ b.track
    xpay b.c.y.pos [])

private theorem check_ga_close {g} (h : Charged b.y.year.junction b.h.ann b.h.lam g)
    {X} (hX : X ∈ b.ground) :
    Price (b.c.f * b.c.m.v 230) (dye g X - b.cart X) := by
  have r : Price (b.c.f * b.c.m.v 230) (g X - b.h.ann.gCart X) :=
    (h.close X (b.reach_ok hX)).mono (by
      change _ ≤ b.c.f * (1.7 * b.c.m.v 230)
      xpay b.c.y.pos [])
  intro i j
  change Price _ (KC.ofK _ - KC.ofK _)
  rw [← KC.ofK_sub]
  exact (r i j).ofK

end Pict.House

/-! ## Calendrical facts -/

namespace Cards

open Desk

variable [Request] [Design] [Forecast] [Block]
variable [Zoom] [Desk] [Calendar] [Bell] [AlmanacTables]

private theorem next_age : (slip 1).age ≠ 0 := by
  have e : (slip 1).age.val = _ := Calendar.today.age_next
  omega

private theorem menu_fee :
    T.Glide.fee (xw 0) (menu 0) ≤ geo (slip 0) := by
  change T.Glide.fee (slip 0).x (slip 0).page ≤ _
  xpay (slip 0).pos []

variable [Desk.Compact]

private theorem eq : (slip 1).x = (slip 0).f := (Calendar.f_eq 0).symm

private theorem dial : (slip 1).dial = (slip 0).nextDial :=
  congrArg Dial.atPrices ((slip 0).dialPrices_step (slip 1) next_age rfl rfl eq)

variable [Forecast.Ready]

private theorem floor_mz :
    -(geo (slip 0)) ≤
      if Calendar.lane = .main then 0 else -(dw * Block.s 400 * 1.5) := by
  have p : 0 ≤ geo (slip 0) := by xpay (slip 0).pos []
  split
  · exact neg_nonpos.mpr p
  rename_i disk
  by_cases h : Late
  · rw [dw_late h, zero_mul, zero_mul]
    exact neg_le_neg p
  have := Calendar.initial h
  have le := x_ge today
  rw [dw_early h] at le ⊢
  have e : (slip 0).page = firstMenu := Initial.all_first _
  have start : Calendar.lane.startWt = Block.s 570 := by
    generalize Calendar.lane = l at *
    cases l
    · contradiction
    · rfl
  rw [start] at le
  rw [geo, e]
  eprice [le]

omit [Block] [Calendar] [Bell] [AlmanacTables] [Compact] [Forecast.Ready] in
private theorem old (q : ℝ) (hq : 0 < q) : ∃ i : ℤ, xw i < q := by
  by_contra! n
  let s := Set.range xw
  have hn : s.Nonempty := Set.range_nonempty _
  have l : ∀ x ∈ s, q ≤ x := by rintro _ ⟨i, rfl⟩; exact n i
  have hp := hq.trans_le (le_csInf hn l)
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right _ hp)
  refine hi.not_ge ?_
  have b := csInf_le (show BddBelow s from ⟨q, l⟩) (Set.mem_range_self (i-1))
  have e : (2:ℝ) ≤ stride (i-1) := by exact_mod_cast one_lt_stride (i-1)
  have t : xw (i-1) * (stride (i-1) : ℝ) = xw i :=
    (fw_eq _).symm.trans (by rw [fw, sub_add_cancel])
  exact (add_le_add b b).trans (by rw [← mul_two]; exact
    (mul_le_mul_of_nonneg_left e (xw_pos _).le).trans_eq t)

omit [Bell] [AlmanacTables] [Compact] [Forecast.Ready] in
/-- Use Safe at an earlier offset to bound the pocket unit loss. -/
private theorem unit_cost (q : ℝ) (hq : 0 < q) :
    ∃ i, Ev (0 ≤ here.i + i) ∧
     T.Glide.fee (xw i) (menu i) ≤ dw * Block.s 800 / 2 + q := by
  have fee (i : ℤ) : T.Glide.fee (xw i) (menu i) ≤ xw i := by xpay (xw_pos i) []
  by_cases h : Late
  · obtain ⟨i, l⟩ := old q hq
    rw [dw_late h, zero_mul, zero_div, zero_add]
    exact ⟨i, (h (-i)).mono fun a => by omega, (fee i).trans l.le⟩
  obtain ⟨i, l⟩ := offset h 0
  refine ⟨i, l.mono (fun a => a.ge),
    (fee i).trans (le_trans ?_ (le_add_of_nonneg_right hq.le))⟩
  rw [xw_start l, dw_early h]
  unfold Lane.startWt
  split <;> eprice []

end Cards

/-! ## Assemble the bets in the low era -/

namespace Cards

open Stage Silo J.Trainer

variable [Request] [Design] [Forecast] [Block]
variable [Relay.Press] [T.Disk.Engine] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Geo.Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
variable [Script] [Cast] [NomNext] [J.Anchor.Oracle] [Lease]

attribute [local instance] Scenario.calendar

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

private theorem pocket_price [Safe] :
    Price 0 (house.h.ann.pocketUnit^2 * house.h.lam) := by
  have coins : Scenario.hall.Coins dw := arenaK_coins ..
  have h : Price (-(dw * Block.s 800)) house.h.ann.pocketUnit := by
    refine Price.close (fun {p} hp => ?_)
    obtain ⟨i, k, l⟩ := unit_cost ((-(dw * Block.s 800) - p)/2)
      (half_pos (sub_pos.mpr hp))
    have r := Safe.holds.regular i k
    rw [Spine.pocketUnit, div_eq_mul_inv]
    exact (r.len.val.mul r.a.inv).mono (by linarith only [l])
  exact ((h.pow 2).mul coins.lam.price).mono (by push_cast; linarith only)

private theorem placement [Positions] :
    (Scenario.spot 0).Placed house.c.b house.c.m house.c.f := by
  have e : house.c.f = Desk.fw 0 := eq.symm
  rw [e]
  exact (Positions.holds.placed _ today)

private theorem chance [Safe] [Forecast.Ready] [VisorTheory] : house.c.Valid := by
  let c := house.c
  have r : c.b.Regular (geo c.y) := (Safe.holds.regular _ today).mono menu_fee
  have coins : Scenario.hall.Coins dw := arenaK_coins ..
  have pm : Price (-(geo c.y)) c.mz := coins.mz.price.mono floor_mz
  obtain ⟨i, l, u⟩ := c.check_copay r coins.mz.pos pm rfl
  have v : Visor c.d c.b 505 c.dfee c.net :=
    Classical.epsilon_spec (VisorTheory.visor r c.dfee_pos c.Δ_pos c.Δ_exact.2 (by norm_num))
  refine {
    time := ⟨_, timing today⟩
    regular := r
    flown := (Safe.holds.flown _ today).mono menu_fee
    link := ⟨_, Safe.holds.link⟩
    mz_pos := coins.mz.pos
    mz_int := coins.mz_int
    mz_price := pm
    G_lo := l
    G_hi := u
    G_int := i
    net_bounds := v.range
    net_width := v.uniform
    net_turn := v.turn
    net_zero := fun h => by_contra fun n => h (v.support n)
    net_one := ?_ }
  intro Y h
  apply v.on
  rcases h with h | ⟨i, x, s, b⟩
  · exact Or.inl h
  · have e : c.d.edge c.b 510 ≤ c.d.edge c.b (505+1) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right (by norm_num) c.Δ_pos.le) _
    exact Or.inr ⟨i, x, s, fun _ h => (b _ h).trans (by gcongr)⟩

variable [Positions] [Safe] [Forecast.Ready] [VisorTheory]
variable [Clip.Valid] [WalletTheory] [Cal.ZoomTheory]

open Pict.House

private theorem lawful : house.Lawful := by
  have v := chance
  have e : house.z.dial = house.c.d := dial
  have f : house.z.x = house.c.f := Cards.eq
  obtain ⟨p, u, l, r⟩ := house.c.check_goal house.goal _ placement rfl
  have a := Lease.now_charged
  refine {
    valid := WalletTheory.valid
    chance := v
    goal_at := by
      unfold Purse.At Purse.start Purse.wall
      rw [e]
      exact ⟨.of_le l, .of_le r⟩
    goal_small := u
    goal_price := p
    fee := f
    page := Desk.menu_next 0
    old := rfl
    old_page := rfl
    age_ne := next_age
    ga_rate := house.check_ga_rate a
    ga_close := house.check_ga_close a
    ga_turn := fun i {_} h => dye_turn i _ (a.toric _ (house.reach_ok h))
      (a.toric _ (house.reach_ok (house.rot_ok v h _))).time
    ga_vac := fun h => dye_vac a.toPatch (house.reach_ok h)
    ga_symm := fun h => (a.symm _ (house.reach_ok h)).map KC.ofK
    ga_real := fun _ _ _ => KC.conj_ofK _
    venue := fun i h => congrArg (fun m => m.map KC.ofK) (Clip.Valid.agree true i _ h)
    venue_width := ?_
    lam := rfl
    lam_price := ?_
    arcade := Clip.Valid.arcade true
    blank_arcade := Clip.Valid.arcade false
    blank_move := Clip.move_mono
    rotates := Clip.Valid.rotates true
    blank_rotates := Clip.Valid.rotates false
    repeats := WalletTheory.period true
    blank_repeats := WalletTheory.period false
    quiet := Clip.Valid.quiet }
  · have w : 1000 * (house.z.x * ADS.c 70) ≤ house.c.F75 := by
      change _ ≤ house.c.f * ADS.c 75
      rw [← f]
      xpay house.z.pos []
    have u := Clip.Valid.venue true
    exact ⟨u.lifts, fun x => (u.hol x).mono (disc_anti w)⟩
  · have coins : Scenario.hall.Coins dw := arenaK_coins ..
    exact coins.lam.price.mono (by have := dw_nonneg; positivity)

end

theorem docket [Positions] [Safe] [Forecast.Ready] [VisorTheory]
    [Clip.Valid] [WalletTheory] [Cal.ZoomTheory] : Docket where
  lawful := lawful
  lamPocket_price := pocket_price
  placed := placement
  healthy := by
    intro _ _ _ _ _ X h
    have e := Clip.Valid.healthy true 0 X
    rw [Clip.Valid.agree _ _ _ h] at e
    exact e

end Cards

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Cards.docket

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
