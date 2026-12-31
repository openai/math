module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sunlight.Halo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Round
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.SunlightSunExtra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.OpeningPilot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Legacy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.TBridgeBlend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.StageContrib
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# The upper field through the years

ADS rattach; installing Sunlight blend through annual calculations.

* First `day`, at standard port. Near its inner edge we use that the
  opened outer metric is priced close to venue, and hence the drift
  through the blended layer is affordable.
* Start-up correction respects all slow shifts; we can take the
  advance coefficient arbitrary (bounded). We also check `patchOK`, a
  global derivative bound on drift without slow shift; we pass this through
  the years. See `Budgeted.plaid` for globalization by periodicity.
* At varying zooms, `current` is the blend seen by each scenario. Early we
  may reuse day. Late (`patchOK`) we get explicit drift bounds since the
  advance is off, transferring from real derivative estimates.
* This packages `SunTheory` and `SunExtra`, including analytic-width
  estimates directly at each zoom (`clear` + `Lamp.Ready` lemmas).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sunlight

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
section
open scoped KArith

open Ultra ZoomCalc
open Stage Station Silo Harbor AxK
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

lemma relax [Zoom] {c d : K} {g : KMat 4 4} (h : Wholesome c g)
    (hd : 0 < d) (le : d ≤ c) : Wholesome d g where
  symm := h.symm
  size i j := (h.size i j).trans (inv_anti₀ hd le)
  inv_size i j := (h.inv_size i j).trans (inv_anti₀ hd le)
  det := h.det.trans (neg_le_neg le)
  time := h.time.trans (neg_le_neg le)
  spatial p := by
    apply le_trans _ (h.spatial p)
    exact mul_le_mul_of_nonneg_right le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

variable [Request] [Design] [Forecast] [Block]

section Dawn

lemma dayWeight :
    letI := Dawn.desk .main; letI := Dawn.calendar .main
    Calendar.dw = 1 := by
  let := Dawn.desk .main
  let := Dawn.calendar .main
  apply Calendar.dw_early
  exact Calendar.early_of_le (i:=0) 0 (.of_forall le_rfl)

lemma dayScale : Scale standard := by
  let := Dawn.desk .main
  let := Dawn.calendar .main
  have E : standard.dw = Calendar.dw := dayWeight.symm
  exact ⟨zero_le_one, fun q => (Calendar.read_power q).1, fun q => by
    rw [E]; exact (Calendar.read_power q).2.exactPrice⟩

variable [Bell] [AlmanacTables]

lemma season : Ev (0 < period) ∧ Moderate period := by
  let := Dawn.desk .main
  let := Dawn.calendar .main
  refine ⟨.of_forall ?_, ?_⟩
  · exact mul_pos (lt_of_lt_of_le zero_lt_one AlmanacTables.multiple_bounds.1)
      (div_pos (by positivity) ((pow_pos m_pos _).trans_le Bell.slow_bounds.1))
  · have e := Calendar.read_multiple.mul
      (((Reads.ofNat 2).mul (Reads.real Real.pi)).div Calendar.read_slow Calendar.tag_slow.ne_zero)
    exact e.moderate

variable [Morn] [Shed] [Vista]

def day (a : K) : Lamp :=
  ⟨standard, T.Bridge.venue .main, Vista.venue .main, a⟩

variable [Shed.Start] [T.Bridge.Outlook]

lemma day_ready {a} (ha : Price 0 a) : (day a).Ready :=
  prepare (T.Bridge.Outlook.view .main) dayScale Shed.Start.safe ha

variable [Morn.Ready] [AxK.Theory]

omit [T.Bridge.Outlook] [Vista] in
lemma outer_day {x} (hx : x ∈ standard.bay) : x ∈ outer 4.5 := by
  refine ⟨Or.inl (hx.2.2.trans (by karith)), hx.1, Or.inl ?_⟩
  have d := direction_dom hx.1
  rw [Reads.uniq (Morn.Ready.height_ok.models d (.rep _))
      (Shed.Start.safe.height_model d (.rep _))]
  have g : 0 < standard.gap := dayScale.pos _
  karith [g, hx.2.1]

variable [Relay.Beacon] [Relay.Grain] [Backdrop] [DawnStock] [Ell.KRespond]
  [Pilot] [Forecast.Ready]

omit [T.Bridge.Outlook] in
lemma epoch_price (a : K) {x} (hx : x ∈ standard.bay) (hs : x ∈ shell 0.38) :
    Price Morn.toll (standard.shed x - (day a).venue x) := by
  have shr : srad x ≤ 3.99 := by karith [(abs_le.mp hs).2]
  have h₁ := Shed.Start.lit x hx shr
  have h₂ := Morn.Ready.opening x (outer_day hx)
  have bound : Morn.toll ≤ 0.7 * s 800 := by
    rw [Pilot.toll]; unfold Year.f openingYear; simp only [Lane.startWt]
    eprice []
  change Price _ (_ - dawnVenueK x)
  rw [← Pilot.early hs]
  simpa using (h₁.mono bound).add h₂

lemma day_price {a} (ha : Price 0 a) (v x) :
    Price Morn.toll ((day a).lit v x - (day a).venue x) := by
  rw [Lamp.lit, add_sub_cancel_left]
  by_cases hx : face (day a).port x = 0
  · rw [hx, zero_smul]; exact .zero
  have r := day_ready ha
  obtain ⟨hs, hb⟩ := r.live hx
  let t := (day a).advance v
  rw [← (r.toric x).time t]
  have shifted : shiftT t x ∈ shell 0.38 := by simpa [shell, srad_shiftT] using hs
  have h := epoch_price a (Lamp.bay_time hb t) shifted
  have cost : Price 0 (face (day a).port x) := by
    rw [face, Sun.screenK]
    exact (Price.mul (.smoothTransition _) (.smoothTransition _)).mono (by karith)
  exact (cost.smul h).mono (zero_add _).symm.le

lemma day_budget {a} (ha : Price 0 a) : Budgeted (day a) where
  toReady := day_ready ha
  scale := dayScale
  full := rfl
  budgeted v x := (day_price ha v x).mono Pilot.large

lemma day_year {a} (ha : Price 0 a) (v x) :
    Price ((Dawn.slip .main).f * (Dawn.slip .main).page.v 234.2)
      ((day a).lit v x - (day a).venue x) := by
  apply (day_price ha v x).mono
  rw [Pilot.toll]
  unfold Slip.f Year.f openingYear
  rw [Dawn.page_eq, Dawn.x_eq]
  simp only [Lane.startWt]
  eprice []

lemma day_plaid [ArcTheory] [ElemTheory] [TransferTheory] :
    Ev (Plaid (bar (Vista.venue .main) - Vista.venue .main) (d ^ s 798)) := by
  apply (day_budget Price.zero).plaid period season.2
  refine ((season.1.and Shed.Start.raw).and
    ((T.Bridge.Outlook.view .main).toric rfl)).mono ?_
  exact fun ⟨⟨hp, raw⟩, t⟩ => cycles hp raw fun x => (t x).1

end Dawn

variable [Morn] [Shed] [Vista]

def patchOK : EnvTest := fun p =>
  letI := p.world
  p.lane = .main → Plaid (p.sun - p.venue) (d ^ s 798)

stage_ok patchOK

variable [Script]

theorem patchDisk [Play] [DiskEnv] : patchOK.Disk where
  done _ := .of_forall fun _ _ h => Lane.noConfusion h

variable [Bell] [AlmanacTables]

theorem patchMain [Play] [MainEnv] [AxK.Theory] [ArcTheory] [ElemTheory] [TransferTheory]
    [T.Bridge.Outlook] [Morn.Ready] [Shed.Start] [Forecast.Ready]
    [Relay.Beacon] [Relay.Grain] [Backdrop] [DawnStock] [Ell.KRespond] [Pilot] :
    patchOK.Main where
  done := day_plaid.mono fun h _ _ _ => h

/-! ## A scenario -/

open Desk Stage.Scenario
open Calendar (slip today)
attribute [local instance] Scenario.calendar

section

variable [z : Zoom] [Desk] [Compact] [Scenario]

def current : Lamp :=
  ⟨scenario, venue, point.venue, if (slip 0).age = 0 then 1 else 0⟩

omit [Morn] [Shed] in
lemma advance_eq (u) : advance u = current.advance u := by
  simp only [advance, Lamp.advance, current]
  split <;> simp

lemma sun_eq : sun = current.lit := by
  funext v x
  rw [sun, advance_eq]
  rfl

omit [Morn] [Shed] in
lemma pace : Price 0 current.a := by
  simp only [current]
  split
  · exact .one
  · exact .zero

omit [Morn] [Shed] [Vista] [Bell] [AlmanacTables] in
lemma dwelling : scenario.dw = Calendar.dw := by
  classical
  by_cases h : Late
  · simp [scenario, h, Calendar.dw_late h]
  · simp [scenario, h, Calendar.dw_early h]

omit [Morn] [Shed] in
lemma now_scale : Scale current.port := by
  refine (show Scale scenario from ⟨?_, fun q => (Calendar.read_power q).1, fun q => ?_⟩)
  · rw [dwelling]; exact Calendar.dw_nonneg
  · rw [dwelling]; exact (Calendar.read_power q).2.exactPrice

omit [Morn] [Shed] [Vista] in
lemma not_late (h : (slip 0).age = 0) : ¬ Late :=
  today.early (by rw [h]; decide)

variable (hl : lane = .main)
include hl

omit [Morn] [Shed] [Vista] in
lemma take [Forecast.Ready] :
    scenario.dw * (s 650 : ℝ) ≤ (slip 0).x := by
  rw [dwelling]
  apply le_trans _ (Calendar.x_ge today)
  rw [show Calendar.lane = .main from hl]
  apply mul_le_mul_of_nonneg_left _ Calendar.dw_nonneg
  simp only [Lane.startWt]
  eprice []

variable [T.Bridge.Outlook]

lemma immediate [Morn.Ready] [Shed.Start] [AxK.Theory] [Forecast.Ready]
    [Relay.Beacon] [Relay.Grain] [Backdrop] [DawnStock] [Ell.KRespond] [Pilot]
    (h : ¬ Late) :
    Budgeted current ∧
    ((slip 0).age = 0 → ∀ v x,
      Price ((slip 0).f * (slip 0).page.v 234.2)
        (current.lit v x - current.venue x)) := by
  have zz := Scenario.zoom h
  subst z
  have ep : scenario = standard := by
    simp [scenario, standard, h]
    congr 1; funext u; exact Scenario.actual h
  have ev : (fun [UIdx] => point.venue) = (fun [UIdx] => Vista.venue .main) := by
    funext u
    change @Vista.venue _ _ _ _ _ lane world = _
    rw [hl, Scenario.actual h]
  have eq : current = day current.a := by
    conv_lhs => rw [current, venue, ep, ev]
    rfl
  rw [eq]
  refine ⟨day_budget pace, fun h0 => ?_⟩
  rw [Calendar.dawn today h0, show Calendar.lane = .main from hl]
  exact day_year pace

variable [T.Bridge.Survey]

omit [Morn] [Shed] in
lemma visible :
    T.Bridge.View mag current.port.dw T.Bridge.Outlook.C .main T.Bridge.nowAxle
      current.venue current.source := by
  rw [← hl, show current.port.dw = Calendar.dw from dwelling]
  exact T.Bridge.Survey.view

variable [Legacy] [Harbor.Stable]

lemma ready : current.Ready :=
  prepare (visible hl) now_scale (Harbor.Stable.safe hl) pace

lemma clear (x) (hx : (0.075:K) ≤ (srad x - 3) / scenario.s) :
    Hol current.venue (disc (space current.port) x) :=
  crisp (visible hl) (ready hl) now_scale.size.symm x
    (le_trans (by karith) hx)

variable [AxK.Theory]

lemma healthy [GenericTheory] [Warden.LowTheory] {x} (hx : x ∈ current.port.bay) :
    Healthy (current.port.shed x) := by
  have r := ready hl
  have hr : 2.25 ≤ srad x := by
    karith [hx.2.1, r.gap_pos, r.size_pos, (r.height_size _ (direction_unit hx.1)).1]
  have cl := r.close x hx 0 (by decide) 0 (by rw [Cart.size_zero]; exact zero_le_one)
  rw [iterZ_zero, Pi.sub_apply] at cl
  have near := BigZ.size_matrixK_le_iff.mp cl
  have tiny : current.port.pow (s 280) ≤ 1e-100 :=
    (now_scale.tiny (by eprice [])).trans (by karith)
  have small : Wholesome 1e-6 (Screen.schwarz 1 x) :=
    relax (wholesome_schwarz hr) (by karith) (by karith)
  exact (small.stable (r.symm x hx) (fun i j => (near i j).trans tiny)).healthy
    (by karith) (by zprice [])

lemma strike [Forecast.Ready] {u t}
    (ht : Round (slip 0).time.inherited (slip 0).time.slow u t) (v x) :
    sun (v + u) (AxK.shiftT t x) = sun v x := by
  rw [sun_eq]
  apply (ready hl).shift
  rw [← advance_eq, advance]
  have := ht.strike today hl
  rw [ite_add,zero_add]
  exact this

lemma late [ArcTheory] [TransferTheory] [patchOK.Read]
    (h : Late) : Drift venue sun (scenario.d ^ s 798) := by
  rw [sun_eq]
  have eq : current.a = 0 := ite_eq_right fun h0 => not_late h0 h
  apply (ready hl).late now_scale eq
  exact Scenario.good.mono fun g => patchOK.Read.get _ g hl

end

/-! ## Assembly -/

variable [AxK.Theory] [ArcTheory] [ElemTheory]
variable [T.Bridge.Outlook] [T.Bridge.Survey] [Legacy] [Harbor.Stable]

theorem extra : SunExtra where
  extra hl v x hx := by
    rw [sun_eq]
    exact (ready hl).lit_base _ le_rfl (clear hl x hx)

variable [Forecast.Ready] [TransferTheory] [GenericTheory] [Warden.LowTheory]
variable [Relay.Beacon] [Relay.Grain] [Backdrop] [DawnStock] [Ell.KRespond] [Pilot]
variable [Morn.Ready] [Shed.Start] [patchOK.Read]

theorem theory : SunTheory where
  main h := {
    width := by rw [sun_eq]; exact (ready h).uniform
    budget := take h
    symm := by rw [sun_eq]; exact (ready h).symmetry
    time := strike h
    drift := by
      by_cases l : Late
      · exact late h l
      rw [sun_eq]
      exact (immediate h l).1.drift
    models := by rw [sun_eq]; exact (ready h).models
    tame := (ready h).tame_draft
    early h0 := by rw [sun_eq]; exact (immediate h (not_late h0)).2 h0
    shedHealthy hx _ := healthy h hx
    shift ht := by
      rw [advance_eq] at ht
      rw [sun_eq]
      exact (ready h).shift ht
    sharp := by
      rw [sun_eq]
      exact fun v x hx => (ready h).sharp (clear h x hx.1) v
    collar := by rw [sun_eq]; exact (ready h).collar now_scale
  }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Sunlight.theory
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Sunlight.extra
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Sunlight.patchMain
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Sunlight.patchDisk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sunlight
