module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace.Platform
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.PalaceInterval
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomSweepPlay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Economics of exposure

Uses the surviving price agreements at ingress to an era,
to pay the next nomination (and on geometric overlap, pay
for matching). This takes only single-year results.

See ADS `rattach`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open Ultra ZoomCalc Silo Stage Stage.Scenario

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Script] [Cast]
attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

section
open scoped XPay
variable [Zoom] [Desk] [Desk.Compact] [Scenario]
omit [Aperture] [Vista] [Cast]

theorem interval_charge :
    (z).x * (z).page.v 226 ≤ (y).year.sweepStart ∧
    (y).year.sweepStart ≤ 4 * Fare.pay y := by

  eprice []

theorem matching_charge :
    (y).x ≤ (y).year.sweepStart ∧
    (y).x ≤ (y).x * (y).page.v 234.6 := by
  xpay (y).pos []

end

variable [Station.Backdrop] [Station.DawnStock] [Ell.KRespond] [Harbor.Morn] [Harbor.Shed]
variable [TrayBed] [TrayPlate] [Shade]

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

/-- A current payment before extending the era. -/
def Heard (b : Bool) (v : K) (start : Cloth K) : Prop :=
  ∃ o, Survives b v o ∧ Price (y).year.sweepStart (o.g - start)

variable {b : Bool} {v : K} {start : Cloth K}
omit [Station.Backdrop] [Station.DawnStock] [Ell.KRespond] [Harbor.Morn] [Harbor.Shed] [Aperture] [Vista]

theorem Heard.entry (h : Heard b v start) {x} (hm : mask b x ≠ 0) :
    Price (y).year.sweepStart (start x - TrayBed.g v x) := by
  obtain ⟨o,clear,hg⟩ := h
  exact (((clear.bed x hm).mono interval_charge.2).sub_trans (hg x)).sub_symm

theorem Heard.pay (h : Heard b v start) {x} (hm : 1/5 < mask b x) :
    Price ((z).x * (z).page.v 226) (start x - TrayBed.g v x) :=
  (h.entry (ne_of_gt (lt_trans (by norm_num) hm))).mono interval_charge.1
end

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

def topRange (x : KV 4) :=
  3.1995 ≤ Hall.radius x ∧ Hall.radius x ≤ 3.2605

def lapRange (x : KV 4) :=
  (2.7395 ≤ Hall.radius x ∧ hall.R x ≤ 0.00045) ∨ -0.11 ≤ hall.off x

structure Visit : Prop where
  upper (v) : Heard true v (sun v)
  lower (v) : Heard false v twinMist
  rim (x) : topRange x → mask true x ≠ 0
  lap (x) : lapRange x → mask false x ≠ 0
  beyond (x) : topRange x → sun 0 x = Harbor.scenario.shed x

end

class Listener : Prop where
  listen [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : lane = .main → Visit

theorem interval [Listener] : Interval where
  upper main v _ ramp := ((Listener.listen main).upper v).pay ramp
  lower main v _ ramp := ((Listener.listen main).lower v).pay ramp

theorem farewell [Listener] [Ell.Respond] [Station.DawnProgram] [Station.BoxOffice] : Farewell where
  upper main _ x lo hi := by
    have e := Listener.listen main
    rw [← e.beyond x ⟨lo,hi⟩]
    exact ((e.upper 0).entry (e.rim x ⟨lo,hi⟩)).sub_symm.mono matching_charge.1
  lower main _ x hx := by
    have e := Listener.listen main
    exact ((((Station.BoxOffice.ticket main).close x).mono matching_charge.2).sub_trans
      (((e.lower 0).entry (e.lap x hx)).mono matching_charge.1)).sub_symm
  vacant main _ u hu h := by
    have e := Listener.listen main
    obtain ⟨_,clear,_⟩ := e.lower 0
    exact clear.vacant u (e.lap _ (.inr h)) hu

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.Palace.interval SmoothBranching.ADS.Ext.Room.Palace.farewell

open Ultra ZoomCalc Silo Stage Stage.Scenario AxK

variable [Request] [Design] [Forecast] [Block]
variable [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]

/-! ## Exposure to the upper field -/

attribute [local instance] Scenario.calendar

private theorem half [UIdx] : Calendar.visit d ≤ 1/2 := by
  have h := (@Block.tiny _ _ _ Scenario.world).log (Nat.zero_le _)
  rw [pow_zero] at h
  rw [← Real.exp_log Calendar.visit_d_pos]
  calc
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (neg_neg (Real.log (Calendar.visit d)) ▸ neg_le_neg h)
    _ ≤ 1/2 := by
      rw [Real.exp_neg, one_div]
      gcongr
      simpa [one_add_one_eq_two] using Real.add_one_le_exp (1:ℝ)

theorem pow_small {r : ℝ} (hr : 10 ≤ r) :
    Harbor.scenario.pow r ∈ Set.Ioc 0 0.001 := by
  have h := Calendar.read_power r
  refine ⟨h.2.pos, ?_⟩
  rw [show (0.001:K) = 1/1000 by norm_num]
  refine h.1.le (.div .one (.ofNat _) (by norm_num)) (.of_forall ?_)
  intro u
  calc
    Calendar.visit d ^ r ≤ Calendar.visit d ^ ((10:ℕ):ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge Calendar.visit_d_pos Calendar.visit_d_lt.le hr
    _ ≤ (1/2:ℝ)^(10:ℕ) := by
      rw [Real.rpow_natCast]; exact pow_le_pow_left₀ Calendar.visit_d_pos.le half _
    _ ≤ _ := by norm_num

theorem spin : Harbor.scenario.s = Harbor.scenario.pow T.sVal := by
  refine congrArg K.of (funext fun u => ?_)
  exact (Real.rpow_sub Calendar.visit_d_pos _ _).symm

theorem spin_small : Harbor.scenario.s ∈ Set.Ioc 0 0.001 :=
  spin.symm ▸ pow_small (by price [])

theorem inlet : Harbor.scenario.gap ∈ Set.Ioc 0 0.001 :=
  pow_small (by unfold Harbor.width; price [])

section
variable [Vista] [Bell] [AlmanacTables] [Harbor.Morn] [Harbor.Shed]

theorem beyond [AxK.Theory] (safe : Harbor.scenario.Safe)
    (x) (hx : topRange x) : sun 0 x = Harbor.scenario.shed x := by
  change 3.1995 ≤ srad x ∧ srad x ≤ 3.2605 at hx
  obtain ⟨hl,hr⟩ := hx
  have r : srad x ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hl)
  have rr : srad x ^ 2 = ksp x ⬝ᵥ ksp x :=
    K.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  have u : sdir x ⬝ᵥ sdir x = 1 := by
    unfold sdir
    rw [smul_dotProduct, dotProduct_smul, ← rr, sq, smul_eq_mul, smul_eq_mul,
      inv_mul_cancel_left₀ r, inv_mul_cancel₀ r]
  rw [sun_eq inlet.1, advance_zero, shiftT_zero]
  · have p : 0 ≤ Harbor.scenario.pow (s 270) := (Calendar.read_power _).2.pos.le
    linarith only [hl, inlet.2, spin_small.2, mul_nonneg p spin_small.1.le, (safe.height_size _ u).2]
  · exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hr]⟩

end
section
variable [Aperture] [Vista]

theorem s_pos : 0 < hall.s := spin_small.1

theorem s_le : hall.s ≤ 1 := spin_small.2.trans (by norm_num)

theorem d_nonneg : 0 ≤ hall.d := Calendar.stamp_scale.pos.le

theorem tight : 0 ≤ Plate.tight hall := by
  unfold Plate.tight
  have := d_nonneg
  positivity

theorem s_low [Forecast.Ready] [Bell] [AlmanacTables] (main : lane = .main) :
    Low (Calendar.slip 0).x hall.s := by
  change Low _ Harbor.scenario.s
  rw [spin]
  refine (Calendar.read_power _).2.low.mono
    (le_trans ?_ (Calendar.x_ge (Calendar.run le_rfl)))
  refine mul_le_mul_of_nonneg_left ?_ Calendar.dw_nonneg
  rw [show Calendar.lane = .main from main]
  dsimp only [Lane.startWt]
  price []

end

omit [Block] [Script] [Desk] [Desk.Compact] [Scenario]

theorem tiny (y : Slip) (e : y.X = mon (-y.x)) : y.X⁻¹ < 1/10000 := by
  have h : High 0 y.X⁻¹ := by
    rw [e]
    rw [mon_neg, inv_inv]
    exact (ExactPrice.mon _).price.high y.pos
  exact (le_abs_self _).trans_lt ((h.abs_lt
    ((ExactPrice.one.low.div (Price.ofNat 10000) (by norm_num)).mono (by norm_num))).trans_le
      (le_of_eq (abs_of_pos (by norm_num))))

theorem line (y : Slip) (e : y.X = mon (-y.x)) : Plate.line y.X ≤ 0.112 := by
  unfold Plate.line
  linarith only [tiny y e]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace
