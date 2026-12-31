module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.VintageRim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Silver.FillVintagePewter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Venue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Final
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.RepairTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloDaylight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Placing the private birth disk

For the private-disk treatment at the first stage (ADS `tprivate`;
see also `dann`, `tglide`), work throughout at the block zoom. We
identify the geometry for placement of the cup-sleeve and for the
band estimates.

* `Birth.Home`: the two special hypotheses on the step (disk lane,
  age zero). Price and sleeve geometry. In particular, the `Pewter`
  overlap arithmetic applies to today's year and dial.
* `Birth.Y`: the map to belt-radius coordinates. `Birth.field`: a
  broad meridian disk, several belt radii; `Birth.region`: the
  cup-sized working disk for private Ward recovery. We give inner
  and outer bounds in terms of the **final** level function and
  compare to the naked pitch function.

These are at one step in a `Scenario`; in particular not claiming a
stationarity through years. The venues at this step are the
world-indexed venues.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Birth

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped KArith
open ZoomCalc Ultra Stage
open Stage.Scenario
open Calendar (slip)
open Silo Glide Disk
open Sleeve

variable [Request] [Design] [Forecast] [Block]

section

attribute [local instance] Scenario.calendar

variable [Bell] [AlmanacTables] [Script] [Desk] [Desk.Compact] [Scenario]

structure Home (j : Center) : Prop where
  lane : lane = .disk j
  age : (slip 0).age = 0

abbrev today := slip 0

def silver : Silver := ⟨today.year, ann, today.dial, today.dialPrices.W⟩

namespace Home

variable {j : Center} (h : Home j)

include h

theorem early : ¬Desk.Late := Calendar.today.early (by rw [h.age]; decide)

theorem slip_eq : today = Dawn.slip (.disk j) :=
  (Calendar.dawn Calendar.today h.age).trans (congrArg Dawn.slip h.lane)

theorem page : today.page = firstMenu := by rw [h.slip_eq, Dawn.page_eq]

theorem x : today.x = s 570 := by rw [h.slip_eq, Dawn.x_eq]; rfl

theorem mag_eq : mag = Magnitude.base := by
  unfold mag Magnitude.base
  congr 1
  funext t
  refine Reads.of_eq ((Reads.mon t).congr (.of_forall ?_))
  intro u
  rw [stepR_eq, Scenario.actual h.early]; rfl

theorem oldPage : today.oldPage = firstMenu := by
  obtain ⟨u, e⟩ := (Dawn.link (.disk j)).oldPage.exists_point
  rw [h.slip_eq, ← e, Dawn.opening]; rfl

theorem W : today.dialPrices.W = s 570 * D.Dial.startupW firstMenu := by
  have e : today.age = 0 := h.age
  simp only [Slip.dialPrices, e, h.oldPage, h.x, BEq.beq, D.Dial.fees]
  rfl

section

variable [Ridge] [Loop] [Cap] [Echo]

theorem echoed :
    Echoed (.base (.disk j)) ann point.env.ann Silver.pewter := by
  have : Echoed .. := Echo.holds
  rwa [belt, h.mag_eq, h.lane, spineWidth, ite_eq_right h.early, h.lane] at this

theorem orient : ann.orient = 1 :=
  h.echoed.position.orient.trans (ite_eq_right (by nofun))

theorem weight [Forecast.Ready] : silver.Weight where
  regular := h.echoed.regular
  orient := h.orient
  a_pos := mon_pos _
  a_exact := by
    rw [mul_comm]
    exact ExactPrice.mon _
  fee_pos := mul_pos (div_pos (Nat.cast_pos.mpr (c_pos (by decide))) (by karith)) (mon_pos _)
  fee_exact := by
    show ExactPrice _ (c 42 / 2 * mon silver.fee)
    zprice [@c_pos _ _ 42 (by decide)]
  brass_fee := by
    show 1e10 * Silver.brass ≤ today.dialPrices.W
    rw [h.W]; eprice []
  fee_a := by
    show today.dialPrices.W < 10 * today.x
    rw [h.W, h.x]; eprice []

end

theorem upon [Aperture] [Vista] [Entry] :
    Upon Silver.pewter (¬Desk.Late) hall venue point.venue := by
  have : Upon .. := Entry.holds
  rwa [costNow, ite_eq_right h.early, h.lane, cost, ite_eq_right (by nofun)] at this

section

variable [Aperture] [Vista]

theorem hall_lane : hall.lane = .disk j := h.lane

section
omit [Aperture]

theorem venue_raw [u : UIdx] :
    point.venue = Vista.venue (.disk j) := by
  show (@Vista.venue _ _ _ _ _ Scenario.lane world) = _
  rw [actual h.early, h.lane]

theorem venue_eq :
    venue = shadowZ _ _ (Vista.venue (.disk j)) := by
  unfold venue; congr 1; funext u; exact h.venue_raw

end

theorem hall_mz : hall.mz = K.of (T.mz) := by
  unfold hall arenaK
  simp only [h.lane, arena, ite_eq_right (show Lane.disk j ≠ .main by nofun)]
  congr 1; funext u; exact congrArg (fun t : UIdx => letI : UIdx := t; T.mz) (actual h.early)

end

section

variable [Ridge] [Loop] [Cap] [Echo]

theorem quiet_eq : ann.quiet = mon (s 475) := h.echoed.quiet

theorem ann_a : ann.a = 1 := h.echoed.regular.a_one h.orient

theorem level (X) : ann.level X = ann.pitch X - ann.pdag := by
  rw [Glide.Ann.level, Glide.Ann.x, h.ann_a, one_mul]

variable [Fleet] [Glide.Inner] [Forecast.Ready]

/-- The working sleeve goes all the way up to (and across)
the nominal rim, but stays clear of the seam of the naked bridge input. -/
theorem naked {X} (hx : -0.021 * ann.quiet ≤ ann.level X) :
    -(Glide.quiet .base (.disk j)) ≤ (Fleet.naked (.disk j)).spine.pitch X -
       (Fleet.naked (.disk j)).spine.p₀ := by
  have r := Glide.Inner.related h.early
  rw [h.lane] at r
  let L := Lane.disk j
  have : (s 475 : ℝ) < charge L 1.59 := by
    simp only [L, charge, firstF, Lane.startWt, Menu.ratio]
    eprice []
  rw [h.level] at hx
  have q : Glide.quiet .base (.disk j) = ann.quiet := h.quiet_eq.symm
  have pos := h.echoed.regular.quiet.pos
  have b : Low ((s 475) : ℝ) (0.1 * ann.quiet) := by rw [h.quiet_eq]; zprice []
  have d := High.abs_lt ⟨_, this, r.compare.pitch X⟩ b
  rw [abs_of_pos (mul_pos (by karith) pos), abs_lt] at d
  rw [q]
  have pd : ann.p₀ = (Fleet.naked (.disk j)).spine.p₀ := r.p₀
  karith [hx, d.2, (abs_le.mp h.echoed.regular.pdag).1, pd, pos]
end
end Home
end

/-! ## Meridian scales -/

section
omit [Forecast]

abbrev beltOf (j : Center) : Belt := .base (.disk j)

variable [Ridge] [Loop]

def Y (j : Center) (Z : KV 2) : KV 2 :=
  (εZ / K.real (Loop.L (.disk j))) • Z

def field (j : Center) : Set (KV 2) :=
  {Z | ∃ r : ℝ, r < 4 ∧ krad (Y j Z) < K.real r}

variable {j : Center} {Z : KV 2}

omit [Ridge] in
lemma field_lt (hZ : Z ∈ field j) : krad (Y j Z) < 4 := by
  obtain ⟨r, hr, h⟩ := hZ
  exact h.trans ((K.real_strictMono hr).trans_eq (map_ofNat _ 4))

omit [Ridge] in
lemma field_price (hZ : Z ∈ field j) : Price 0 (Y j Z) := by
  intro i
  have b : Price 0 (4 : K) := by zprice []
  exact b.of_abs_le ((Rim.abs_coord_le _ i).trans ((field_lt hZ).le.trans (le_abs_self _)))

variable [Loop.Layout]

lemma cost_Y {p : ℝ} (hZ : Price p Z) : Price (εVal + p) (Y j Z) := by
  have h : ExactPrice 0 (scale (beltOf j)) := scale_price _
  have : Price εVal (εZ / scale (beltOf j)) := by zprice [h]
  exact this.smul hZ

lemma disc_Y {Z' : KV 2} {p : ℝ} (h : Z' ∈ disc p Z) :
    Y j Z' ∈ disc (εVal + p) (Y j Z) := by
  rw [mem_disc, Y, Y, ← smul_sub]
  obtain ⟨q, hq, k⟩ := mem_disc.mp h
  exact ⟨_, add_lt_add_right hq _, cost_Y k⟩

lemma recover (j) (Z) : scale (beltOf j) • Y j Z = εZ • Z := by
  show scale _ • (εZ / scale (beltOf j)) • Z = _
  rw [smul_smul, mul_div_cancel₀ _ (scale_pos _).ne']

lemma field_broad (h : Z ∈ field j) : Price 0 (εZ • Z) := by
  rw [← recover j]
  simpa only [zero_add] using (scale_price _).price.smul (field_price h)

lemma field_wide {p : ℝ} (hp : 0 ≤ εVal + p) (hZ : Z ∈ field j) : disc p Z ⊆ field j := by
  rintro Z' h
  obtain ⟨r, hr, g⟩ := hZ
  obtain ⟨t, hrt, ht⟩ := exists_between hr
  refine ⟨t, ht, ?_⟩
  have h₁ : High 0 (krad (Y j Z') - krad (Y j Z)) :=
    disc_anti hp (Rim.krad_sub (disc_Y h))
  have h₂ : ExactPrice 0 (K.real t - K.real r) := by
    rw [← map_sub]; exact .real (sub_ne_zero.mpr hrt.ne')
  have b := h₁.abs_lt h₂.low
  rw [abs_of_pos (sub_pos.mpr (K.real_strictMono hrt)), abs_lt] at b
  karith [g, b.2]

lemma core_radius (h : Price 0 Z) : krad (Y j Z) < 0.01 := by
  have hy : Y j Z ∈ disc 0 0 := by
    rw [mem_disc, sub_zero]
    exact ⟨_, by eprice [], cost_Y h⟩
  have r := Rim.krad_sub hy
  rw [mem_disc, Rim.krad_zero, sub_zero] at r
  have v := r.abs_lt (show Low 0 (0.01 : K) by zprice [])
  rw [abs_of_pos (show (0 : K) < 0.01 by karith)] at v
  exact (abs_lt.mp v).2

lemma Y_surjective (j) : Function.Surjective (Y j) := by
  have n : εZ / scale (beltOf j) ≠ 0 := div_ne_zero (mon_pos _).ne' (scale_pos _).ne'
  exact fun y => ⟨_, smul_inv_smul₀ n y⟩
end

/-! ## The working disk -/

open ZoomCalc.GenericAPI

section

abbrev radius : ℝ := Silver.brass - DVal

variable [Ridge] [Loop] [Script] [Desk] [Desk.Compact] [Scenario]

def cup (j : Center) := pupil ann (beltOf j)
def region (j : Center) := {Z | εZ • Z ∈ (cup j).through radius}

section

variable {j : Center} (g : Placed ann (beltOf j) radius)
variable [Loop.Layout] [SizeTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
include g

theorem bottom {Z} (hx : Z ∈ region j) :
    krad (Y j Z) ≤ 1.002 ∧ ∀ t z, -0.021 * ann.quiet ≤ ann.level ((beltOf j).send t z (Y j Z)) := by
  apply g.bottom
  rw [recover]; exact hx

theorem region_field : region j ⊆ field j :=
  fun _ hx => ⟨2, by norm_num, (bottom g hx).1.trans_lt (by rw [map_ofNat]; karith)⟩

theorem contains {X} (hx : -0.02 * ann.quiet ≤ ann.level X) :
    ∃ Z ∈ region j, ∃ t z, (beltOf j).send t z (Y j Z) = X := by
  obtain ⟨y, t, z, hy, e⟩ := g.contains hx
  obtain ⟨Z, rfl⟩ := Y_surjective j y
  rw [recover] at hy
  exact ⟨Z, hy, t, z, e⟩
end

namespace Home
variable [Bell] [AlmanacTables] [Loop.Layout] [Cap] [Echo]
variable {j : Center} (h : Home j)
include h

/-- All points within the sharp core (bounded ring scale in the
price sense) are on the deep side and clear of the quiet collar. -/
lemma core {Z : KV 2} (hZ : Price 0 Z) (t z) :
    let X := (beltOf j).send t z (Y j Z)
    ann.quiet ≤ ann.level X ∧ ¬ann.Quiet (ann.pitch X) := by
  have y : length2 (Y j Z) ≤ 0.9 := by
    rw [length_eq]
    exact (core_radius hZ).le.trans (by karith)
  have r := h.echoed
  have g := r.position.center t z y
  rw [h.orient] at g
  have l : 2 * ann.quiet < ann.wide := by
    karith [r.regular.quiet_small, r.regular.near_small, r.regular.near.pos]
  intro X
  have p := r.regular.quiet.pos
  rw [h.level]
  refine ⟨by karith [p, g, l, (abs_le.mp r.regular.pdag).2], fun f => ?_⟩
  karith [p, g, l, (abs_lt.mp f).2]

end Home

end

/-! ## Venue width and gap -/

section

variable [Script] [Desk] [Desk.Compact] [Scenario] [Vista]

def vault := repairK ann venue

abbrev stout : ℝ := 1e80 * (s 476 : ℝ)

variable [Bell] [AlmanacTables]

abbrev budget := 1.71 * today.f * today.page.K

namespace Home

variable [Aperture]
variable {j : Center} (h : Home j)
include h

lemma hall_m : hall.m = mon (s 800) := by
  have hm : hall.m = mag.pow (s 800) := rfl
  rw [hm, h.mag_eq]; rfl

lemma hall_lam [Forecast.Ready] : Price today.year.cap hall.lam := by
  rw [Hall.lam, h.hall_m]
  refine (show Price (s 800) _ by zprice []).mono ?_
  show today.x * today.page.ratio * today.page.v 241 ≤ s 800
  rw [h.x, h.page]; eprice []

variable [Entry] [Warden.RepairTheory]

lemma repair : Warden.RepairLaw ann venue Silver.pewter :=
  Warden.RepairTheory.law h.upon.regular.toRegular _

lemma vault_width : UniformZ stout vault := by
  have w := h.repair.width h.upon.width
  exact ⟨w.lifts, fun X => (w.hol X).mono (disc_anti (by eprice []))⟩

lemma vault_mink (X) (hx : 4 ≤ Hall.radius X) : vault X = keta 4 :=
  (h.repair.far X hx).trans (h.upon.mink _ hx)

lemma vault_time {t} (ht : IntK (t / (2 * K.pi))) (X) :
    vault (AxK.shiftT t X) = vault X := h.repair.time (h.upon.time ht X)

open scoped Matrix in
lemma vault_axial {z} (hz : IntK (hall.mz * z / (2 * K.pi))) (X) :
    vault (AxK.rot z X) = AxK.rotM z * vault X * (AxK.rotM z)ᵀ :=
  h.repair.axial (h.upon.axial hz X)

attribute [local instance] Scenario.calendar

lemma gap (X) : Price budget (vault X - venue X) := by
  have e : bill hall.lane = budget := Entry.charge 0 Calendar.today h.age
  rw [← e]
  exact h.repair.price X (h.upon.ticket h.early X)

variable [Warden.LowTheory]

omit [Warden.RepairTheory] in
lemma healthy_venue (X) : Healthy (venue X) :=
  (h.upon.wholes _).healthy (by karith) (by zprice [])

lemma healthy_vault (X) : Healthy (vault X) := by
  have hp : 0 < budget := by
    dsimp only [budget, Slip.f, Menu.K]
    eprice [today.pos]
  exact (h.healthy_venue _).transfer (h.repair.symm X (h.upon.symm X)) ⟨_, hp, h.gap X⟩

omit [Warden.LowTheory] in
lemma vault_quiet [Ridge] [Loop] [Cap] [Echo] {X}
    (hx : |ann.level X| ≤ ann.quiet / 3) : vault X = ann.gCart X := by
  apply Warden.RepairTheory.central h.upon.regular venue X
  rwa [show hall.ann = ann from rfl, h.ann_a, one_mul]

end Home
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Birth
