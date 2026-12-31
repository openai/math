module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Forge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Invite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCash

/-!
# Running the polar forge

Supply the environmental conditions for building kits and using them
in eras: static estimates and choice of widths; comparison warranties;
and the special width budgets offered in the role of the polar actor.

Cf. `Forge` and ADS rgeo.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open Ultra ZoomCalc Stage Silo ZoomCalc.Cart Set ZoomCalc.BigZ DSL Geod

namespace Booth

/-! ## Budgets -/

variable [Request] [Design] [Block]

theorem sVal_lb : 1 ≤ T.sVal := by
  unfold T.sVal T.hVal T.εVal
  eprice []

theorem sVal_pos : 0 < T.sVal := zero_lt_one.trans_le sVal_lb

theorem mh_lb : 1 ≤ T.hVal / 1000 := by unfold T.hVal; eprice []

theorem cheap : 5 * T.sVal ≤ s 610 := by
  unfold T.sVal T.hVal T.εVal
  eprice []

theorem cover : 2 * T.sVal + s 610 ≤ s 620 := by
  unfold T.sVal T.hVal T.εVal
  eprice []

omit [Request] [Design] [Block] in
theorem lower_by [Zoom] {t : ℝ} {x y : K} (p : High t x) (q : ExactPrice t y) (s : 0 < y) :
    x ≤ y :=
  (le_abs_self _).trans ((p.abs_lt q.low).le.trans (abs_of_pos s).le)

variable [Forecast] [Zoom]

def yen (y : Slip) : ℝ := y.x * y.page.v 210

variable [Desk] [Calendar]

theorem spin_nn : 0 ≤ spin :=
  mul_nonneg Calendar.dw_nonneg sVal_pos.le

variable {y : Slip} (h : Capital y)
include h

theorem wide_x : y.fee.wide < y.x := by
  have k := h.tailored
  eprice [k.wide_pos, k.wide_narrow, k.narrow_deep, k.deep_finer, k.finer_old, k.old_mul]

theorem spin_x : spin < y.x := by
  have e : Calendar.dw * s 790 < y.x := h.patterns.x_base.trans (by eprice [y.pos])
  apply lt_of_le_of_lt _ e
  apply mul_le_mul_of_nonneg_left _ Calendar.dw_nonneg
  unfold T.sVal T.hVal T.εVal
  eprice []

theorem yen_big : 5 * spin < yen y := by unfold yen; eprice [spin_x h, y.pos]

theorem yen_wall : 2 * spin + yen y < y.x * y.page.v 216 := by
  unfold yen; eprice [spin_x h, y.pos]

theorem yen_jet : 2 * spin + yen y < y.x * y.page.v 220 :=
  (yen_wall h).trans (by eprice [y.pos])

theorem wide_wall : y.fee.wide < y.x * y.page.v 216 :=
  (wide_x h).trans (by eprice [y.pos])

theorem fine {r : Hy (Almanac ℝ)} (l : y.toAlmanac.Link r) {w}
    (n : 0 ≤ w) (u : w ≤ y.x * c 95) :
    Fine (Lode.cost (spin+w)) (r.leaflet.tau cell) := by
  have p : Lode.cost (spin+w) < y.year.pen cell 20000 := by
    refine lt_trans ?_ (h.pitch cell)
    change 10000 * _ < _ * (y.x * c 99)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add (spin_x h).le u)
      (by norm_num)) ?_
    eprice [y.pos]
  have k : 0 ≤ Lode.cost (spin+w) :=
    mul_nonneg (by norm_num) (add_nonneg spin_nn n)
  exact ⟨_, _, l.leaflet.knob h.leaflet .., h.leaflet.knob .., k.trans_lt p, p.le⟩

end Booth

/-! ## Calling conditions -/

attribute [local instance] makeYard

variable [Request] [Design] [Forecast] [Block]
  [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista]
  [T.Bridge.Outlook] [Bell] [RoundTheory]
  [Margin] [Grain] [Intake] [Lode]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

/-- Information on hand for dispatching kits. -/
structure Booth (p : Province) : Prop where
  depot : p.Depot
  ceiling : p.hall.d ≤ K.real Margin.ceiling
  invited : Invited
  audit {a : Stagebill} : a.OK p → Audit a
  move {e : Ensemble} : e.OK p → e.pair → Move e.y.b e.z.b
  supply {a : Stagebill} : a.OK p → ∀ b, Supplied a.b b
  join {e : Ensemble} : e.OK p → ∀ b, Joined e.coupon b

namespace Booth

variable {p : Province} (h : Booth p)
include h

local notation "d" => p.hall.d
local notation "σ" => p.hall.s

/-! ## Scale bounds -/

theorem σ_pos : 0 < σ := h.depot.s_eq.symm ▸ season.pos _

theorem σ_price : ExactPrice spin σ :=
  h.depot.s_eq.symm ▸ h.depot.mag.exactPrice _

theorem σ_le : σ ≤ d := by
  rw [h.depot.s_eq, h.depot.d_eq, ← season.one]
  exact season.anti sVal_lb

theorem mh : season_mh ≤ K.real Margin.ceiling := by
  refine le_trans ?_ h.ceiling
  rw [h.depot.d_eq, ← season.one]
  exact season.anti mh_lb

theorem grain : Real.sqrt Grain.p ≤ 1 / 10^100 :=
  Real.sqrt_le_iff.mpr ⟨by positivity, h.invited.tiny.trans (by
    rw [div_pow, one_pow, ← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide)))⟩

theorem city (b) : City p.hall b spin := by
  refine ⟨⟨⟨h.σ_pos, ?_, ?_⟩, ?_, ?_, ?_, spin_nn, ExactPrice.real Grain.pos.ne', h.σ_price⟩⟩
  · simpa [cape] using K.real_strictMono Grain.pos
  · simpa [cape] using K.real_strictMono (Real.sqrt_pos.mpr Grain.pos)
  · change K.real (Real.sqrt Grain.p) ^ 2 = _
    rw [← map_pow, Real.sq_sqrt Grain.pos.le]; rfl
  · simpa only [cape, map_div₀, map_pow, map_ofNat, map_one] using K.real_strictMono.monotone h.grain
  · refine (h.σ_le.trans h.ceiling).trans ?_
    change _ ≤ K.real Grain.p ^ _
    rw [← map_pow]
    have x : Grain.p ≤ 1 := h.invited.tiny.trans ((div_le_one (by positivity)).mpr
      (one_le_pow₀ (by norm_num)))
    exact K.real_strictMono.monotone (h.invited.small.trans
      (pow_le_pow_of_le_one Grain.pos.le x (by decide)))

theorem coin (j : ℕ) : Price 0 (d ^ j) := by
  rw [← h.depot.pow_d]
  exact (h.depot.mag.exactPrice _).price.mono
    (mul_nonneg Calendar.dw_nonneg (Nat.cast_nonneg _))

theorem mild : d ^ s 610 ≤ σ ^ 5 := by
  rw [← h.depot.pow_d, h.depot.s_eq]
  change _ ≤ season.pow T.sVal ^ 5
  rw [season.pow_nat, Nat.cast_ofNat, mul_comm]
  exact season.anti cheap

theorem wall : d ^ s 620 ≤ σ ^ 2 * d ^ s 610 := by
  rw [← h.depot.pow_d, ← h.depot.pow_d, h.depot.s_eq]
  change _ ≤ season.pow T.sVal ^ 2 * _
  rw [season.pow_nat, Nat.cast_ofNat, mul_comm T.sVal, ← season.add]
  exact season.anti cover

theorem jet : d ^ s 649 ≤ d ^ s 620 := by
  rw [← h.depot.pow_d, ← h.depot.pow_d]
  exact season.anti (by eprice [])

variable [GenericTheory]

/-- Meeting the Lode comparison hypotheses at a fraction of a calendar power. -/
theorem wiggle {y z : Brochure} {b v w l} (hall : y.hall = p.hall)
    (hl : l ∈ Icc 0 1)
    (g : Round.jetClose (y.nom v) (z.nom w) (d ^ s 649 * l))
    (u : ∀ i, ∀ x ∈ trench, size (fields y b i (v, x) - fields z b i (w, x)) ≤ d ^ s 620 * l) :
    Lode.Changed ((display y b).shell v) ((display z b).shell w) (y.hall.d ^ s 610 * l) := by
  rw [hall]
  have axis : ((display y b).shell v).bay.s = σ := congrArg Hall.s hall
  have nn := pow_nonneg h.depot.d_pos.le (s 610)
  have lim : d ^ s 620 * l ≤ ((display y b).shell v).bay.s^2 * (d ^ s 610 * l) := by
    rw [axis, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h.wall hl.1
  refine ⟨mul_nonneg nn hl.1, by rw [axis]; exact (mul_le_of_le_one_right nn hl.2).trans h.mild,
    fun x hx j hj a ha => (g x hx j hj a ha).trans
      ((mul_le_mul_of_nonneg_right h.jet hl.1).trans lim), fun i x hx => ?_⟩
  let P := fields y b i (v, x) - fields z b i (w, x)
  exact (size_fst_le P.2).trans ((size_snd_le P).trans ((u i x hx).trans lim))

/-! ## Single events -/

section
variable {a : Stagebill} (k : a.OK p) (b : Bool)
include k

theorem sway (v w) :
    Lode.Changed ((display a.b b).shell v) ((display a.b b).shell w)
      (a.b.hall.d ^ s 610 * min 1 |w-v|) := by
  refine h.wiggle k.hall ⟨le_min zero_le_one (abs_nonneg _), min_le_left ..⟩ ?_ ?_
  · rcases le_total |w-v| 1 with lt | gt
    · rw [min_eq_right lt]; exact h.depot.jet_sway k.taut le_rfl lt
    · rw [min_eq_left gt, mul_one]; exact h.depot.jet k.taut k.taut v w
  · intro i x hx
    rw [abs_sub_comm, ← k.hall]
    exact (h.supply k b).lips i hx

/-- Licit bill implies we can run a batch. -/
theorem batch : Batch a.b b spin a.w season_mh (d ^ s 295) where
  kitK v := by
    change castK ⟨cape (shadowCard a.b.print).hall b, a.b.nom v, Pole.supply a.b b v⟩
      (shadowCard a.b.print).year = _
    rw [k.card, ← k.hall]; rfl
  kitRaw := rfl
  supplied := h.supply k b
  city := by rw [k.hall]; exact h.city b
  firing := h.invited.firing h.mh ..
  profile v := by rw [k.hall]; exact h.depot.round k.taut v
  metric := k.taut.width
  nonneg := k.nonneg
  coin := by rw [k.hall]; exact h.coin _
  penny := by rw [k.hall]; exact h.coin _
  sway := h.sway k b
  literate := k.literate
  yearLink := k.edition.date
  bayLink := ⟨k.edition.link.s, .real _, .real _, Ev.of_forall rfl⟩
  fine := fine (h.audit k).capital k.edition.date k.nonneg k.width
  wide := (h.audit k).capital.tailored.stamps.wide.exactPrice
  positive := (h.audit k).capital.tailored.wide_pos

end

/-! ## Inter-year drift -/

variable {e : Ensemble} (k : e.OK p)
include k

section
variable (b : Bool) (v : K)

/-- Secular drift: enough here for a size comparison rather than price. -/
theorem shift :
    Lode.Changed ((display e.y.b b).shell v) ((display e.z.b b).shell v)
      (e.y.b.hall.d ^ s 610) := by
  rw [← mul_one (e.y.b.hall.d ^ s 610)]
  refine h.wiggle k.y.hall ⟨zero_le_one, le_rfl⟩ ?_ ?_
  · rw [mul_one]; exact h.depot.jet k.y.taut k.z.taut v v
  · intro i x hx
    rw [mul_one, ← k.y.hall]
    exact (h.join k b).diff i v hx

/-- Sharper price in case of a pair, when our inputs have change rates. -/
theorem shift_pair (pair : e.pair) :
    Lode.Changed ((display e.y.b b).shell v) ((display e.z.b b).shell v)
      (mon (yen e.y.b.slip)) := by
  have cap := (h.audit k.y).capital
  let Y := mon (yen e.y.b.slip)
  have axis : ((display e.y.b b).shell v).bay.s = σ := congrArg Hall.s k.y.hall
  have pos : 0 < σ^2 * Y := mul_pos (pow_pos h.σ_pos _) (mon_pos _)
  have fee : ExactPrice (2 * spin + yen e.y.b.slip) (σ^2 * Y) := by
    unfold Y; zprice [h.σ_price]
  refine ⟨(mon_pos _).le, ?_, ?_, ?_⟩
  · rw [axis]
    exact lower_by ((Price.mon _).high (yen_big cap)) (by zprice [h.σ_price]) (pow_pos h.σ_pos _)
  · obtain ⟨i, j, c⟩ := k.pair pair
    have a : Event p 0 e.y.b e.y.w := by rw [← i]; exact k.y
    have z : Event p 1 e.z.b e.z.w := by rw [← j]; exact k.z
    rw [axis]
    intro x hx u hu r hr
    exact (h.depot.jet_change a z c v x hx u hu r hr).trans
      (lower_by ((Price.mon _).high (yen_jet cap)) fee pos)
  · intro i x hx
    rw [axis]
    have g := (h.join k b).price i v hx
    exact lower_by ((price_size.mpr g.snd.fst).high (yen_wall cap)) fee pos

end

theorem year (b) : DriftYear e.y.b e.z.b b := by
  have hall := k.z.hall.trans k.y.hall.symm
  have g := h.batch k.y b
  have f := h.batch k.z b
  constructor
  · intro v c hc
    rw [← neg_sub, size_neg]
    exact g.drift f hall (h.shift k b v) (berth_cabin hc)
  · intro v c hc
    by_cases pair : e.pair
    · rw [← neg_sub]
      exact (price_size.mp ((Price.mon _).of_le (size_nonneg _)
        (g.drift f hall (h.shift_pair k b v pair) (berth_cabin hc)))).neg
    · rw [k.solo (by simpa using pair), sub_self]
      exact Price.zero

/-! ## The inter-year pulse comparison -/

omit [GenericTheory] in
theorem width : e.y.b.slip.fee.wide ≤ e.z.b.slip.fee.wide := by
  by_cases pair : e.pair
  · rw [← (h.move k pair).interlace.past_fee]
    have t := (h.audit k.z).capital.tailored
    exact (le_mul_of_one_le_right t.past_pos.le (by norm_num)).trans t.past_wide.le
  · rw [k.solo (by simpa using pair)]

variable [ShootAPI] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [IntegrationTheory]

theorem erodes : Erodes e.coupon := by
  intro i b v
  have cap := (h.audit k.y).capital
  have g := h.batch k.y b
  have pos := cap.tailored.stamps.wide.pos
  cases i with
  | false =>
    refine g.erosion (z := e.y.b) g pos le_rfl ?_
    intro x _ j
    rw [sub_self]; exact High.zero
  | true =>
    refine g.erosion (h.batch k.z b) pos (h.width k) fun x hx j => ?_
    exact ((h.join k b).price j v hx).fst.high (wide_wall cap)

/-! ## Improved credits -/

omit k in
theorem venue {a : Stagebill} (g : a.OK p)
    (nom : ∀ v (x : V4 K), 1 ≤ |x 3| → a.b.nom v x = p.venue x)
    (b) : Soaked a.b b 0 := by
  obtain ⟨_, view⟩ := h.depot.view
  refine (h.batch g b).spray.venue _ nom ?_
  intro X big
  exact view.range.crisp _ le_rfl spin_nn (low_of_one
    (((by norm_num : (1:K) ≤ 2).trans big).trans
      (le_add_of_nonneg_left (abs_nonneg _))))

theorem flood [Forecast.Ready] [Desk.Compact] (main : Calendar.lane = .main) :
    Reservoir e.coupon := by
  apply reservoir
  · intro i b
    cases i
    · exact ⟨_, _, (h.batch k.y b).spray⟩
    · exact ⟨_, _, (h.batch k.z b).spray⟩
  · exact fun hy => congrArg Stagebill.b (k.solo (by simp [show e.pair = false from hy]))
  · rintro (_|_)
    · rfl
    · exact k.z.hall.trans k.y.hall.symm
  · change Room.Zones.Wage.Card Calendar.dw e.y.b.slip
    rw [k.y.edition.slip]
    exact Room.Zones.Wage.card main (Calendar.run (by have := k.y.index; omega))

end Booth
end

/-! ## Dispatch -/

variable [Invited] [Rider] [Province.Trust] [Cash] [Wall.TrenchLease]

theorem call [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} (h : p.OK) :
    Booth p :=
  ⟨h.depot, h.margin, inferInstance, Cash.audit h, Cash.move h,
   Wall.TrenchLease.supply h, Wall.TrenchLease.joined h⟩

variable [Geod.Theory] [ArcTheory] [GenericTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [IntegrationTheory]

theorem makeCellar : Cellar where
  board h k b := ((call h).batch k b).board
  year h k b := (call h).year k b

variable [Drizzle.Theory]

theorem makeBoiler [Forecast.Ready] : Boiler where
  water h k b := ((call h).batch k b).water
  soaked h k b := ((call h).batch k b).soaked
  venue h k nom b := (call h).venue k nom b
  reservoir h k := by let := h.compact; exact (call h).flood k h.main

theorem makeRoute : Route where
  bulletin h k b := ((call h).batch k b).bulletin
  erosion h k := (call h).erodes k
  arm h k l t b _ _ := ((call h).batch k b).arm ((call h).batch l b) t

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Pole.makeCellar
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Pole.makeBoiler
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Pole.makeRoute

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole
