module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CivicSunTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sweep.Facts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.OpeningPilot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.StageContrib
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Outlook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetClasp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Panel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heel.RangeUntwist
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloDaylight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Starting-field regularity

For use in the sweeps (ADS rattach).

* `Windward.opens`: in the current scenario, the clearing of the wide
  sweep zone (an input from relay geometry) ensures its target always
  avoids the screen. Thus the upper starting field here actually uses
  the exterior solution. In particular it is vacuum. And we check
  holomorphicity along the special pocket probes.
* `gentle`: at low orders one may also use global secular drift.
  This covers also the lower starting point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sweep

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped KArith

open Ultra ZoomCalc EE.Spot Radial Crew
open Raw (PriceOn)
open Zones hiding Loc radius ray

open Harbor AxK

section
variable [Zoom]

section
open Cal Filter
variable [Cal.ZoomTheory] [AxK.Theory]

variable {t : K} {f g : Point → K} {x : Point}

omit [AxK.Theory] in
theorem nice_shift : niceV (shiftT t) x := by
  intro i
  cases i using Fin.cases
  · exact Laws.add (nice_proj _) (nice_const _)
  · exact nice_proj _

theorem D_shift (hf : nice f (shiftT t x)) (he : (fun y => f (shiftT t y)) =ᶠ[hood x] g)
    (i) : D i g x = D i f (shiftT t x) := by
  rw [← D_congr (Laws.comp hf nice_shift) he, D_comp hf nice_shift]
  change (∑ j, Jac (shiftT t) x j i • D j f (shiftT t x)) = _
  rw [jac_shiftT]
  simp [Matrix.one_apply]

theorem DD_shift (hf : nice f (shiftT t x)) (he : (fun y => f (shiftT t y)) =ᶠ[hood x] g)
    (i j) : D i (D j g) x = D i (D j f) (shiftT t x) := by
  refine D_shift (Laws.diff hf _) ?_ _
  filter_upwards [tendsto_hood nice_shift (Laws.eventually hf), hood_hood he] with y h h'
  exact (D_shift h h' _).symm

theorem wave_vacuum {s g : MetricSlice K} {lam}
    (hs : niceM s (shiftT t x)) (he : (fun y => s (shiftT t y)) =ᶠ[hood x] g)
    (hg : Wholesome 1e-7 (g x))
    (hr : ricci s (shiftT t x) = lam • s (shiftT t x)) :
    ein lam g x = 0 := by
  have eq : s (shiftT t x) = g x := hood_self (p := fun y => s (shiftT t y) = g y) he
  have m : EE.IsMetric (g x) := ⟨hg.symm, isUnit_iff_ne_zero.mpr (whole_det hg).ne_zero⟩
  have e' (k l) : (fun y => s (shiftT t y) k l) =ᶠ[hood x] (fun y => g y k l) :=
    he.mono (fun _ h => congrFun (congrFun h k) l)
  have d : dm g x = dm s (shiftT t x) :=
    funext fun _ => Matrix.ext fun k l => D_shift (hs k l) (e' k l) _
  have dd : ddm g x = ddm s (shiftT t x) :=
    funext fun _ => funext fun _ => Matrix.ext fun k l => DD_shift (hs k l) (e' k l) _ _
  unfold ricci at hr
  rw [eq, ← d, ← dd] at hr
  have e := (m.einstein_zero_iff (Fintype.card_fin _) ..).mpr hr
  rw [ein, density, EE.density, e]
  simp [EE.raise]

end

theorem shift_sub (t : K) (y x : Point) :
    shiftT t y - shiftT t x = y - x := by
  funext i
  cases i using Fin.cases
  · exact add_sub_add_right_eq_sub ..
  · rfl

variable [Request] [Design] [Block]
variable [Morn] [Shed] [Bell] [AlmanacTables]

namespace Lamp
variable {p : Port} (hp : p.Safe) [AxK.Theory]
include hp

theorem broad {x} (hx : x ∈ p.bay) : Hol p.shed (disc p.w x) := by
  have h := hp.hol x hx
  intro c ha hd
  have a := h (ha.pair (.const (0, 0))) (fun t ht => ⟨hd ht, by simp⟩)
  exact a.congr (fun _ _ => by simp [rot_zero, shiftT_zero])

theorem arc {A : K → K} {v : K} {x : Point}
    (hx : shiftT (A v) x ∈ p.bay) (pos : p.slow ≠ 0)
    (clock : (∀ v, A v = 0) ∨ ∀ v, A v = v / p.slow)
    {c : K → Pin} {X : K → Point} {φ θ : K → K}
    (hc : Arc c) (hX : Arc X) (hφ : Arc φ) (hθ : Arc θ)
    (path : ∀ t ∈ delta, (c t).2 = shiftT (θ t) (rot (φ t) (X t)) ∧
      High p.w (X t - x) ∧ High p.delay ((c t).1 - v) ∧
      High p.azimuth (φ t) ∧ High p.delay (p.slow * θ t)) :
    Arc (fun t => p.shed (shiftT (A (c t).1) (c t).2)) := by
  let d t := p.slow * (A (c t).1 - A v)
  have hd : Arc d ∧ ∀ t ∈ delta, High p.delay (d t) := by
    rcases clock with e | e
    · have h : d = fun _ => 0 := by funext t; simp [d, e]
      rw [h]
      exact ⟨.const _, fun _ _ => .zero⟩
    · have h : d = fun t => (c t).1 - v := by
        funext t; unfold d; rw [e, e, ← sub_div, mul_div_cancel₀ _ pos]
      rw [h]
      exact ⟨hc.fst.sub (.const _), fun t ht => (path t ht).2.2.1⟩
  have arc : Arc (fun t => (shiftT (A v) (X t), φ t, d t + p.slow * θ t)) :=
    (hol_shiftT ((Arc.const _).pair hX) (Set.mapsTo_univ ..)).pair
      (hφ.pair (hd.1.add ((Arc.const _).mul hθ)))
  refine (hp.hol _ hx arc ?_).congr ?_
  · intro t ht
    obtain ⟨-, h, -, u, q⟩ := path t ht
    exact ⟨by change High p.w (_ - _); rw [shift_sub]; exact h,
      by change High p.azimuth (φ t - 0); rw [sub_zero]; exact u,
      by change High p.delay (_ - _); rw [sub_zero]; exact (hd.2 t ht).add q⟩
  intro t ht
  change p.shed (shiftT _ (rot _ (shiftT _ _))) = _
  dsimp only
  rw [(path t ht).1, rot_shiftT, ← shiftT_add, ← shiftT_add]
  apply congrArg p.shed
  congr 1
  unfold d
  rw [← mul_add, mul_div_cancel_left₀ _ pos]
  abel

end Lamp

@[expose] public section

/-- Clearance and budget seen by a sweep. -/
structure Open (F : Face) (target : Set Pin) (p : Port) (sun : Sheet) (A : K → K) : Prop where
  ok : F.OK
  pocket : F.pocket 10 ⊆ target
  whole : ∀ x, Wholesome 1e-7 (sun x)
  safe : p.Safe
  slow : p.slow ≠ 0
  μ : F.breeze.μ = p.slow
  clock : (∀ v, A v = 0) ∨ ∀ v, A v = v / p.slow
  spatial : p.w ≤ F.frame.T
  angular : p.azimuth ≤ F.breeze.J
  delay : p.delay ≤ F.breeze.J
  ease : p.delay ≤ F.frame.T
  away (x) : x ∈ F.pocket 10 → x ∈ F.roost → Low 0 (cylrad x.2)
  clear (v x) : (v, x) ∈ F.zone 10 ∩ target →
    shiftT (A v) x ∈ p.bay ∧ ∀ z ∈ disc F.frame.T x, p.shed (shiftT (A v) z) = sun (v, z)

namespace Open
variable {F : Face} {target : Set Pin} {p : Port} {sun : Sheet} {A : K → K}
variable (h : Open F target p sun A)
include h

variable [AxK.Theory]

theorem probe [FaceTheory] [ArcTheory] : On (F.probes 10) sun := by
  intro c hc
  have step := (FaceTheory.valid h.ok 10 (by norm_num [levels])).stays _ hc
  have hp : c 0 ∈ F.pocket 10 := step (show (0 : K)∈ delta by simp)
  have c₀ := h.clear _ _ ⟨hp.1, h.pocket hp⟩
  suffices Arc (fun t => p.shed (shiftT (A (c t).1) (c t).2)) from
    this.congr fun t ht => (h.clear _ _ ⟨(step ht).1, h.pocket (step ht)⟩).2 _ (by simp)
  rcases hc with ⟨a, -, path⟩|⟨a, ⟨-, b⟩, path⟩
  · refine Lamp.arc h.safe c₀.1 h.slow h.clock a a.snd (.const 0) (.const 0) ?_
    intro t ht
    have g := (path t ht).1.1
    exact ⟨by rw [rot_zero, shiftT_zero], g.snd.mono h.spatial, g.fst.mono h.ease, .zero,
      by rw [mul_zero]; exact High.zero⟩
  · have size : Price 0 (Zones.radius (c 0).2) := by
      have u := abs_le.mp (h.ok.pocket_small _ hp)
      have pr : Price 0 (4 : K) := Price.ofNat _
      apply pr.of_abs_le
      rw [abs_of_pos (by norm_num : (0 : K) < 4), abs_le]
      constructor <;> karith [u.1, u.2]
    obtain ⟨φ, θ, X, tφ, tθ, tX, cX⟩ := Relay.Heel.untwist
      (h.ok.sigma_price.price.mono h.ok.sp) h.ok.sigma.ne' h.ok.J
      size (h.away _ hp b) a (fun t ht => (path t ht).1)
    refine Lamp.arc h.safe c₀.1 h.slow h.clock a tX tφ tθ ?_
    intro t ht
    obtain ⟨e, g, m, w, -⟩ := cX t ht
    rw [h.μ] at m
    exact ⟨e, w.mono (h.spatial.trans (le_max_left ..)), (path t ht).1.1.mono h.delay,
      g.mono h.angular, m.mono h.delay⟩

variable [Cal.ZoomTheory]

theorem accurate (x) (hx : x ∈ F.zone 10 ∩ target) :
    vacuum (-3 * p.m ^ 2) sun x = 0 := by
  obtain ⟨a, e⟩ := h.clear _ _ hx
  exact wave_vacuum (Cal.niceM_zoom.mpr ⟨_, Lamp.broad h.safe a⟩)
    (Filter.mem_of_superset (disc_mem_nhdsZ _) (fun _ hy => e _ hy)) (h.whole x) (h.safe.ricci _ a)

end Open

end

/-! ## Clearance from screen depth -/

structure Sky (p : Port) (peak : Point → K) : Prop where
  gap : 0 < p.gap
  low : Low p.w p.gap
  small : p.gap ≤ 0.01
  lip : ∀ z x, |peak z - peak x| ≤ 0.01 * Cart.size (z - x)
  below : ∀ z, 2 ≤ srad z → p.height (sdir z) + 25 * p.gap ≤ peak z

variable [GenericAPI.SizeTheory] [AxK.Theory]

omit [Shed] [Bell] [AlmanacTables] in
theorem Sky.clears {p : Port} {peak : Point → K} (h : Sky p peak) {x : Point}
    (hb : |srad x - 3| ≤ 0.30)
    (hz : 3 + peak x ≤ srad x + p.gap) (t) :
    shiftT t x ∈ p.bay ∧
    ∀ z ∈ disc p.w x, 3 + p.height (sdir z) + 20 * p.gap ≤ srad z ∧ |srad z - 3| ≤ 0.36 := by
  have hbx := abs_le.mp hb
  have hg := h.gap
  have ready (z) (d : High p.w (z - x)) :
      3 + p.height (sdir z) + 20 * p.gap ≤ srad z ∧ |srad z - 3| ≤ 0.36 := by
    have size := (Cart.high_size.mpr d).abs_lt h.low
    have r : High p.w (srad z - srad x) := by
      obtain ⟨_, g, e⟩ := d
      exact (price_srad_sub e).high g
    have delta := r.abs_lt h.low
    rw [abs_of_pos hg, abs_lt] at size delta
    have low : 2 ≤ srad z := by karith [hbx.1, delta.1, h.small]
    have lip := abs_le.mp (h.lip z x)
    refine ⟨?_, abs_le.mpr ⟨?_, ?_⟩⟩
    · karith [hz, h.below z low, hg, size.2, lip.2, delta.1]
    · karith [hbx.1, delta.1, h.small]
    · karith [hbx.2, delta.2, h.small]
  refine ⟨?_, ready⟩
  have e : sdir (shiftT t x) = sdir x := by
    simp only [sdir, srad_shiftT, ksp_shiftT]
  have u := (ready x (by rw [sub_self]; exact High.zero)).1
  simp only [Port.bay, Set.mem_ofPred, Set.mem_Icc, srad_shiftT, e]
  exact ⟨by karith [hbx.1], by karith [u, hg], by karith [hbx.2]⟩

end

/-! ### Clearing the peak profile

To carry clearance from the first zoom to a late zoom we
pass through a real inequality.
-/

namespace Ledge
open Relay Ext.Stage Radial.Stage Filter

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [Morn]

@[expose] public section
def visible [UIdx] : Prop :=
  d ^ Harbor.width ≤ 0.01 ∧ ∀ n : V 3, rad n = 1 →
    Morn.heightR n + 25 * d ^ Harbor.width ≤ photonWidth * Peaks.peakR (n 2)

/-- Ask for the clearance at all stages. -/
def clearance (p : Input) : Prop :=
  letI := p.world
  visible

stage_ok clearance

end

variable [Peaks.OK]

omit [Request] [Design] [Forecast] [Block] [Morn] in
theorem read_peak [Zoom] {x : K} {y : Hy ℝ} (r : Reads x y) :
    Reads (Peaks.peakK x) (Peaks.peakR y) :=
  ((Peaks.OK.mid.models trivial r.abs).max
    (Peaks.OK.wall.models trivial r.abs)).max (.real _)

omit [Forecast] [Grain] [Peaks] [Morn] [Peaks.OK] in
theorem width_pos : 0 < Harbor.width := by
  unfold Harbor.width T.sVal T.hVal T.εVal
  eprice []

omit [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [Morn] [Peaks.OK] in
theorem cent [Zoom] : Reads (0.01 : K) (fun [_] => 0.01) := by
  norm_num
  exact Reads.one.div (.ofNat _) (by norm_num)

omit [Forecast] [Grain] [Peaks] [Morn] [Peaks.OK] in
theorem pitch : 25 * mon Harbor.width < T.sZ * mon (s 270) := by
  rw [T.sZ, ← mon_add]
  refine (le_abs_self _).trans_lt (High.abs_lt_mon ?_)
  exact ((Price.ofNat _).mul (Price.mon _)).high (by unfold Harbor.width; eprice [])

section
variable [Beacon] [Silo.Vista] [Station.Backdrop] [Station.DawnStock] [Ell.KRespond]
  [Pilot] [Beacon.Top]

theorem visible_ev : Ev visible := by
  have gap := T.mon_reads Harbor.width
  unfold visible
  apply ev_and.mpr
  constructor
  · refine (gap.ev_lt cent ?_).mono le_of_lt
    rw [show (0.01 : K) = 1 / 100 by norm_num, lt_div_iff₀ (by norm_num)]
    have h := ((Price.mon _).mul (Price.ofNat (A := K) 100)).high
      (by simpa using width_pos : 0 < Harbor.width + 0)
    simpa only [mon_zero] using (le_abs_self _).trans_lt h.abs_lt_mon
  refine ev_forall.mpr (fun u => ev_imp.mpr fun h => ?_)
  obtain ⟨n, rn⟩ : ∃ n : KV 3, Reads n u :=
    Moderate.exists_norm_value ((Moderate.const 1).of_bound (.of_le
      (.of_forall (norm_nonneg _)) (h.mono fun e => (norm_le_rad _).trans e.le)))
  have dot : n ⬝ᵥ n = 1 := by
    have r : Reads (n ⬝ᵥ n) (u ⬝ᵥ u) := Reads.sum fun i _ => (rn.apply i).mul (rn.apply i)
    exact r.eq Reads.one (h.mono fun e => by rw [← rad_sq, e, one_pow])
  have dom : n ∈ heightDom := by
    show High 0 _
    rw [dot, sub_self]
    exact .zero
  have hm : Reads (Beacon.height n) (Morn.heightR u) :=
    (Beacon.good.models dom rn).congr (.of_forall (by intro; rw [Pilot.heightR]))
  refine ((hm.add ((Reads.ofNat _).mul gap)).ev_lt
    (T.sZ_reads.mul (read_peak (rn.apply 2))) ?_).mono le_of_lt
  have p : 0 < T.sZ := mon_pos _
  have e := (div_le_iff₀ p).mp (le_sub_comm.mp (Beacon.Top.fits n).1)
  karith [e, pitch, mon_pos Harbor.width]

theorem all_clear [Stage.Play] (l) (env : Hy Bus) : Play.AllOK clearance l env :=
  visible_ev.mono (fun h _ _ => h)

public theorem main [Script] [Stage.Play] [MainEnv] : clearance.Main :=
  ⟨all_clear _ _⟩

public theorem disk [Script] [Stage.Play] [DiskEnv] : clearance.Disk :=
  ⟨fun _ => all_clear _ _⟩

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.Sweep.Ledge.main SmoothBranching.ADS.Ext.Room.Sweep.Ledge.disk

end

end Ledge

open Ext.Stage Radial.Stage Calendar Relay
attribute [local instance] Scenario.calendar
variable [Request] [Design] [Forecast] [Block] [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]
section

theorem scenario_eq : scenario.dw = Calendar.dw := by
  unfold scenario
  by_cases h : Desk.Late
  · simp [h, dw_late h]
  · simp [h, dw_early h]

theorem stamp : Stamp scenario.w scenario.gap := by
  unfold Port.w
  rw [scenario_eq]
  exact (read_power _).2

theorem gap_read : Reads scenario.gap (Calendar.visit (d ^ Harbor.width)) :=
  (read_power _).1

omit [Forecast] [Script] [Zoom] [Desk] [Desk.Compact] [Scenario] in
theorem photon [UIdx] : photonWidth = d ^ T.sVal :=
  (Real.rpow_sub d_pos _ _).symm

theorem s_read : Reads scenario.s (Calendar.visit photonWidth) := by
  have r := (read_power T.sVal).1
  have e : (fun [UIdx] => Calendar.visit photonWidth) = fun [UIdx] => Calendar.visit d ^ T.sVal :=
    by funext u; exact @photon _ _ _ Calendar.world
  change Reads (K.of (Calendar.visit photonWidth)) (Calendar.visit photonWidth)
  rw [e]; exact r

theorem gap_eq : scenario.gap = scenario.s * scenario.d ^ s 271 :=
  gap_read.eq (s_read.mul (scale_read.pow _)) (.of_forall (by
    intro
    refine (Real.rpow_add visit_d_pos _ _).trans ?_
    exact congrArg₂ (·*·) (@photon _ _ _ Calendar.world).symm (Real.rpow_natCast ..)))

namespace Ledge

variable [Morn] [Shed] [Bell] [AlmanacTables] [Grain] [Peaks] [Peaks.OK]
  [clearance.Read] [AxK.Theory]

theorem sky (hp : scenario.Safe) {peak : Point → K}
    (lip : ∀ z x, |peak z - peak x| ≤ 0.01 * Cart.size (z - x))
    (eqn : ∀ z, 2 ≤ srad z → peak z = scenario.s * Peaks.peakK (sdir z 2)) :
    Sky scenario peak := by
  have v : Ev (Calendar.visit visible) := Scenario.point_good.mono (clearance.Read.get _)
  refine ⟨stamp.pos, stamp.low, gap_read.le cent (v.mono fun h => h.1), lip, ?_⟩
  intro z hz
  have p : 0 < srad z := lt_of_lt_of_le (by norm_num) hz
  have r := model_srad trivial (Reads.rep z)
  let n : Hy (V 3) := (Ax.srad (rep z))⁻¹ • sp (rep z)
  have rn : Reads (sdir z) n := (r.inv p.ne').smul (Reads.rep z).ksp
  have dom : sdir z ∈ heightDom := by
    show High 0 _
    have e : srad z ^2 = ksp z ⬝ᵥ ksp z := K.sq_sqrt
      (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    rw [sdir, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← e,
      sq, inv_mul_cancel_left₀ p.ne', inv_mul_cancel₀ p.ne', sub_self]
    exact High.zero
  rw [eqn _ hz]
  apply ((hp.height_model dom rn).add ((Reads.ofNat _).mul gap_read)).le
    (s_read.mul (read_peak (rn.apply 2)))
  filter_upwards [v, r.ev_pos p] with _ h g
  apply h.2
  rw [rad_smul, abs_of_pos (inv_pos.mpr g)]
  exact inv_mul_cancel₀ g.ne'

end Ledge

/-! ## The wide sweep -/

open Silo
namespace Sky

theorem palm_lb {y : Slip} (h : Wage.Card dw y) : scenario.delay ≤ Wage.palm dw y := by
  unfold Port.delay Wage.palm
  rw [scenario_eq]
  split
  · eprice [dw_nonneg]
  · next h' => eprice [dw_nonneg, h.wide_steep (by omega), h.x_base, y.pos]

theorem d_pos : 0 < scenario.d := stamp_scale.pos

theorem s_pos : 0 < scenario.s := by
  have g := stamp.pos
  rw [gap_eq] at g
  exact pos_of_mul_pos_left g (pow_pos d_pos _).le

variable [AxK.Theory]
theorem away (a : Hall K) (x : KV 4) (hd : a.d = scenario.d)
    (tiny : scenario.d ≤ 0.01) (hb : |srad x - 3| ≤ 0.30)
    (h : x ∈ Panel.crown a) : Low 0 (cylrad x) := by
  have e := h.1 2 (by norm_num)
  rw [hd, map_ofNat, div_le_iff₀ (pow_pos d_pos _)] at e
  have b : scenario.d ^ s 270 ≤ 0.01 :=
    (pow_le_of_le_one d_pos.le (tiny.trans (by norm_num)) (ADS.s_pos (by decide)).ne').trans tiny
  have r := abs_le.mp hb
  have p : 0 < srad x := by karith [r.1]
  have f : |Zones.ray x 3| ≤ 0.02 := by karith [e, b]
  change |(srad x)⁻¹ * x 3| ≤ _ at f
  rw [inv_mul_eq_div, abs_div, abs_of_pos p, div_le_iff₀ p] at f
  have g : |x 3| ≤ 1 := by karith [r.2, f]
  have sq := pow_le_pow_left₀ (abs_nonneg _) g 2
  rw [sq_abs] at sq
  refine ExactPrice.one.low.of_abs_le ?_
  rw [sq_le_sq.symm]
  have lo := pow_le_pow_left₀ (by norm_num) (by karith [r.1] : 2 ≤ srad x) 2
  karith [sq, lo, srad_sq' x]

variable [Grain] [Peaks] [Morn] [Shed] [Bell] [AlmanacTables]
variable [Peaks.OK] [Ledge.clearance.Read]

theorem peak {y : Brochure} (profile : Wallet.Profile y Wallet.peak)
    (hs : y.hall.s = scenario.s) (safe : scenario.Safe) :
    Sky scenario (fun x => scenario.s * Wallet.peak x) := by
  apply Ledge.sky safe
  · intro z x
    rw [← mul_sub, abs_mul, abs_of_pos s_pos, ← hs]
    exact profile.lip z x
  · intro z h
    rw [Wallet.peak, max_eq_right (show 2 ≤ Hall.radius z from h)]
    change _ * Peaks.peakK (z 3 / srad z) = _ * Peaks.peakK ((srad z)⁻¹ * z 3)
    rw [inv_mul_eq_div]

end Sky

open Stage.Scenario
variable [Grain] [Peaks] [Morn] [Shed] [Bell] [AlmanacTables] [Vista] [Loom] [Facia]
@[expose] public section

def arena (y : Brochure) : Set Pin := {x | y.hall.floor x.2 ≤ 0.2}

def windward (y z : Brochure) (windy : Bool) :=
  Panel.wide.face Grain.p dw scenario.slow windy y z

structure Windward (y z : Brochure) (windy : Bool) : Prop where
  ok : (windward y z windy).OK
  pocket : (windward y z windy).pocket 10 ⊆ arena y
  card : Wage.Card dw y.slip
  hd : y.hall.d = scenario.d
  hs : y.hall.s = scenario.s
  profile : Wallet.Profile y Wallet.peak
  clear (x) : x ∈ (windward y z windy).zone 10 ∩ arena y →
    Wallet.peak x.2 - y.hall.d ^ s 271.7 ≤ y.hall.R x.2

structure Lit (sun : Sheet) (A : K → K) : Prop where
  whole (x) : Wholesome 1e-7 (sun x)
  safe : scenario.Safe
  slow : scenario.slow ≠ 0
  clock : (∀ v, A v = 0) ∨ ∀ v, A v = v / scenario.slow
  view (v) : ∃ w, A v = advance w ∧ slice sun v = Scenario.sun w
  tiny : scenario.d ≤ 0.01
variable [Peaks.OK] [Ledge.clearance.Read] [GenericAPI.SizeTheory] [AxK.Theory]

theorem Windward.opens {y z : Brochure} {windy : Bool} {sun A}
    (h : Windward y z windy) (l : Lit sun A) :
    Open (windward y z windy) (arena y) scenario sun A := by
  have space : scenario.w ≤ Wage.wide dw := by
    unfold Port.w Harbor.width Wage.wide
    rw [scenario_eq]
    eprice [dw_nonneg]
  have delay := Sky.palm_lb h.card
  have band {x} (hx : x ∈ arena y) : |srad x.2 - 3| ≤ 0.30 := by
    have b : |srad x.2 - 3| * 4 - 1 ≤ 0.2 := (max_le_iff.mp hx).1
    karith [b]
  refine ⟨h.ok, h.pocket, l.whole, l.safe, l.slow, rfl, l.clock, space,
    le_trans ?_ delay, delay, le_trans ?_ space,
    fun _ hx w => Sky.away _ _ h.hd l.tiny (band (h.pocket hx)) w.2.2, ?_⟩
  · unfold Port.azimuth Port.delay
    rw [scenario_eq]
    eprice [dw_nonneg]
  · unfold Port.delay Port.w Harbor.width T.sVal T.hVal T.εVal
    rw [scenario_eq]
    eprice [dw_nonneg]
  intro v x hx
  have e : 3 + scenario.s * Wallet.peak x ≤ srad x + scenario.gap := by
    rw [gap_eq]
    have b := h.clear _ hx
    rw [h.hd, Hall.R, h.hs, le_div_iff₀ Sky.s_pos] at b
    have c : scenario.d ^ s 271.7 ≤ scenario.d ^ s 271 := pow_le_pow_of_le_one
      Sky.d_pos.le (l.tiny.trans (by norm_num))
      (by exact_mod_cast (by eprice [] : (s 271 : ℝ) ≤ s 271.7))
    change (Wallet.peak x - _) * _ ≤ srad x - 3 at b
    karith [b, mul_le_mul_of_nonneg_left c Sky.s_pos.le]
  have a := (Sky.peak h.profile h.hs l.safe).clears (band hx.2) e (A v)
  refine ⟨a.1, ?_⟩
  intro u hu
  obtain ⟨b, c⟩ := a.2 u (hu.mono space)
  obtain ⟨w, d, t⟩ := l.view v
  rw [d, ← Scenario.sun_eq stamp.pos w u b c, ← t]
  rfl

end

end

/-! ## Gentle prices from secular drift -/

open Silo Stage.Scenario
variable [Vista] [T.Bridge.Outlook] [T.Bridge.Survey]
variable [ArcTheory] [GenericAPI.SizeTheory]

lemma buoy (main : Scenario.lane = .main) {n : ℕ} (hn : n = 1 ∨ n = 2) {v w : ℝ}
    (scale : Wage.sp dw ≤ v)
    {g : K → Cloth K} {a : K}
    (hg : UniformZ w (Function.uncurry g))
    (dr : Drift venue g a) (ha : Price 0 a)
    (x : Point) (b : K) (i : Fin n → Fin 4) (k l : Fin 4) :
    Price (-(n * v)) (iterZ n (fun z => g b z k l) x (fun j => Pi.single (i j) 1)) := by
  let ds : Fin n → Point := fun j => Pi.single (i j) 1
  let e : KMat 4 4 →ₗ[K] K :=
    { toFun m := m k l
      map_smul' _ _ := rfl
      map_add' _ _ := rfl }
  change Price _ (iterZ n (fun z => e (g b z)) x ds)
  have h : HolAt (g b) x := (hg.fix_fst b).holAt x
  rw [h.iterZ_linear]
  suffices Price (-(n * v)) (iterZ n (g b) x ds) from this.entry k l
  have ds1 j k : |ds j k| ≤ 1 := by simp [ds, Pi.single_apply]; split <;> simp
  have view := T.Bridge.Survey.view
  have pos : 0 ≤ v := by
    refine le_trans ?_ scale
    unfold Wage.sp T.sVal T.hVal T.εVal
    eprice [dw_nonneg]
  have diff : Price 0 (iterZ n (fun z => g b z - venue z) x ds) := by
    intro k l
    have c := dr n (by omega) (b, x) (fun j => (0, ds j)) (by simp) ds1 k l
    rw [← iterZ_change (P := fun z => (b, z)) (v := ds) (by intros; simp)] at c
    exact ha.of_abs_le (c.trans (le_abs_self _))
  rw [h.iterZ_sub (view.firm.width.holAt _)] at diff
  have diff' := diff.mono (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg n) pos))
  suffices Price (-(n * v)) (iterZ n venue x ds) by simpa using diff'.add this
  apply Cart.price_size.mp
  have unit j : Cart.size (ds j) ≤ 1 :=
    Cart.size_le_iff.mpr ⟨zero_le_one, fun k => ds1 j k.1⟩
  have le {p : ℝ} {a : K} (pa : Price p a) (h : Cart.size (iterZ n venue x ds) ≤ a) :=
    pa.of_abs_le ((le_of_eq (abs_of_nonneg (Cart.size_nonneg _))).trans (h.trans (le_abs_self _)))
  rcases hn with rfl | rfl
  · exact (le (Price.real _) ((view.span main).one _ ds unit)).mono
      (by simp [pos])
  · have p := (read_power (-(s 350 : ℝ))).2.exactPrice.price
    refine (le p ((view.span main).two _ ds unit)).mono ?_
    unfold Wage.sp T.sVal T.hVal T.εVal at scale
    eprice [scale, dw_nonneg]

open Cal

public theorem gentle (main : Scenario.lane = .main)
    {F : Face} (scale : Wage.sp dw ≤ F.frame.T)
    {g : K → Cloth K} {w} {a : K}
    (hg : UniformZ w (Function.uncurry g)) (dr : Drift venue g a) (ha : Price 0 a)
    (v : K) : Gentle F 10 v (g v) := by
  constructor
  · intro x _ i k l
    change Price _ (D i _ x)
    rw [D_zoom]
    simpa only [Nat.cast_one, one_mul, iterZ_succ, iterZ_zero] using
      buoy main (.inl rfl) scale hg dr ha x v (fun _ => i) k l
  · intro x _ i j k l
    change Price _ (D i (D j (fun z => g v z k l)) x)
    rw [D_zoom, show D j _ = _ from funext (D_zoom j (fun z => g v z k l))]
    simpa only [Nat.cast_ofNat, iterZ_succ, iterZ_zero, Fin.cons_zero, Fin.cons_succ] using
      buoy main (.inr rfl) scale hg dr ha x v (Fin.cons i (fun _ => j)) k l

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sweep
