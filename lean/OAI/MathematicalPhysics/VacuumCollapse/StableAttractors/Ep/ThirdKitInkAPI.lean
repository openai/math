module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInk
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInk -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitTime -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWideAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Convex -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.RayPair -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Buffers -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# Availability of requested print rays

The two print times and reference ray are chosen via `station_roomy`:
a short null flight from the site to the axis, then a slightly later
second print time (time separation `cluster^2`). Print requests
perturb terminal direction within `cluster^3`, so RayPair gives
launch, frequency and direction bounds.

The axis itself is a null ray on the horizon; therefore any printing
ray pairs transversally against its velocity (negative pairing with
an ordinary margin). Indeed, traced back to site time, the axis keeps
an ordinary distance from the site by the district gap. Apply the
ordinary Lipschitz estimate and Hamiltonian convexity. Thus the two
distinct print vertices cannot have rays reaching power-close positions:
the momentum pairing between rays, transported back to their respective
print vertices (`RayPair` contact estimate), would force a small pairing
with the axis velocity there. This yields `ink_apart`, used to place
nominal seats.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

-- begin internal

noncomputable section

open Filter Topology Set

namespace HouseInk
open scoped Dominance EvRW Price Tactic.Generic VDom
open Kit Kit.Buffers Passage Ray Cyl
open scoped Accelerate

class Stocked [Epoch] : Prop extends Source.Config.Ready cfg where
  reg : Reg stationI
  good : Ev station.Good
  period : Ev (station.L = Δ)
  room : Ev (station.Roomy design)

lemma stocked : Usually Stocked := by
  generic[5] ep =>
    have : StationBounds := demand% station_bounds
    exact {
      toReady := demand% ready
      reg := StationBounds.wide_regular .inner
      good := demand% station_good
      period := demand% station_period
      room := demand% station_roomy
    }

variable [Epoch]

lemma shot [Stocked] : Ev (Print stationI station.wideZoom design inkLaunchDir (printTime false)) := by
  evt [Stocked.room] with h
  obtain ⟨p, t, _, g⟩ := h.print
  unfold inkLaunchDir
  apply Classical.epsilon_spec
    (p := fun p => Print stationI station.wideZoom design p (printTime false))
  change ∃ p, Print stationI station.wideZoom design p (Classical.epsilon
    (fun t => ∃ p, Print stationI station.wideZoom design p t))
  exact Classical.epsilon_spec (p := fun t => ∃ p, Print stationI station.wideZoom design p t)
    ⟨_, _, g⟩

lemma offset [Cur] : printTime true = printTime false + cluster ^ 2 := rfl

local notation "r₂" => (cluster ^ 2)

lemma step_pos : Ev (0 < r₂) := by evt []; exact pow_pos cluster_pos _

lemma tiny : r₂ ≺ₒ 1 := by
  have t : Cv r₂ 0 := by simpa using cluster_cv.pow 2
  exact cv_zero_iff.mp t

lemma late_dom (i : ℋ Bool) : printTime i - printTime false ≲ₒ r₂ := by
  refine .of_le ?_
  evt []
  cases i
  · rw [sub_self, norm_zero]; exact abs_nonneg _
  · rw [offset, add_sub_cancel_left]; exact le_rfl

/-! ## The axis generator -/

abbrev axis : ℋ (ℝ → X 4) := station.orbit.ray

section
open StableAttractors.Extensions
open scoped Source.Config
variable [Cur]

lemma clock (t) : axis t 0 = t := station.orbit.ray_time t

def drift (t) := (jac station.orbit.phi (X.cons t focus)).mv (X.cons 1 0)
def orbitP := station.mark.orbit.p
def pole (t) := (dir (orbitP t)).2

structure Travels (t : ℝ) : Prop where
  unit : len (pole t) = 1
  ray : land stationI (axis t) (pole t) = axis
  tangent : Kit.tangent stationI (axis t) (pole t) = drift t
  bearing : bearing stationI (axis t) (pole t) t = pole t
  support (p) : coat stationI (axis t) p ⬝ᵥ drift t ≤ 0

lemma drift_eq [Stocked] (h : station.Good) (t) : HasDerivAt axis (drift t) t := by
  rw [drift, jac_mv, X.cons_one_zero]
  exact ((h.solves.charts.phi_reg _).differentiableAt (by budget cfg [])).along_time

lemma travel [Stocked] (h : station.Good) (t) : Travels t := by
  have o := h.bg.geometry.geo.toStationOpt
  have sol (u) : Sol (station.G .inner) 0 orbitP (uIcc t u) :=
    (o.mark.orbit (o.markDomain (by budget cfg []))).sol.mono (subset_univ _)
  have event_ (u) : event u (orbitP u) = axis u := h.mark_ray _
  have motion (u) : Flows stationI 0 t u (orbitP t) ∧ flow stationI 0 t u (orbitP t) = orbitP u := by
    have g := (sol u).flows.eventually_congr (G' := stationI) (μ' := 0)
    specialize g (fun r _ => ⟨?_, by exact EventuallyEq.rfl⟩)
    · rw [(sol r).flow_eq, event_]
      have lo : rad (axis r) < 1 := (o.horizon .inner).rad_lt_of_gap (h.gap_ray r).le
      have w := station.wide_eq (k := 4*cfg.M)
        (by simpa using o.good) o.pos o.periodic .inner
      exact (continuous_rad.continuousAt.eventually (ge_mem_nhds lo)).mono
        fun _ e => (w e).symm
    have g := g.self_of_nhds
    exact ⟨g.1, g.2.1.symm.trans (sol u).flow_eq⟩
  have m := (motion t).1
  have f : len (pole t) = 1 := freq_dir (freq_pos.mp m.freq_start)
  have pair : (X.tail (axis t), pole t) = dir (orbitP t) := by
    rw [← event_, event, X.tail_cons]; rfl
  have land_ : land stationI (axis t) (pole t) = axis := by
    funext u
    rw [land, run, pair, clock, (motion u).1.dflow_dir, dflow, (motion u).2]
    exact event_ u
  have flows : Flows stationI 0 (axis t 0) t (X.tail (axis t), pole t) := by
    rw [pair, clock]; exact m.to_dir
  have e : bearing stationI (axis t) (pole t) t = pole t := by
    simpa [clock, f] using bearing_self stationI (axis t) (pole t)
  have d := land_deriv flows
  rw [land_, e] at d
  have tangent_ := d.unique (drift_eq h t)
  refine ⟨f, land_, tangent_, e, fun p => ?_⟩
  rw [← tangent_, Kit.tangent, coat, cov, X.dot_cons, mul_one, neg_add_nonpos_iff]
  have s := flows.start
  have b := s.future_base le_rfl
  have ht := s.metric.eventually_temporal.self_of_nhds
  simp only [event, s.rhs_fst, X.cons_tail] at ht b
  exact ham_support ht b p

lemma apart_axis [Stocked] (h : station.Good) (r : station.Roomy design) (t) :
    design.gateRadius ≤ dist (axis t) site := by
  rw [site_eq]
  by_contra! bad
  have g := (r.wide.region _ (subset_closure (r.wide.site _ bad.le))).2.1
  exact g.ne (h.gap_ray _)

end

variable [Stocked]

lemma travels (t : ℋ ℝ) : Ev (Travels t) := Stocked.good.mono fun h => travel h t

lemma pole_aim (t : ℋ ℝ) : Aim (pole t) := (travels t).mono Travels.unit

lemma radius : 0 < design.gateRadius :=
  (Eventually.exists Stocked.room).choose_spec.wide.radius

lemma duration : 0 < design.τ := (Eventually.exists Stocked.room).choose_spec.wide.time

lemma off_axis (t : ℋ ℝ) : (1 : ℋ ℝ) ≲ₒ dist (axis t) site := by
  have e : Ev (design.gateRadius ≤ dist (axis t) site) :=
    (Stocked.good.and Stocked.room).mono fun h => apart_axis h.1 h.2 _
  vdom [radius, e]

local notation "A " i:max => (axis (printTime i))

lemma axis_dom (i : ℋ Bool) : A i - A false ≲ₒ r₂ :=
  ((Stocked.reg.land_along (A false) (pole_aim (printTime false)).shell
    (printTime false) (printTime i)).trans (late_dom i)).congr (by
      evt [travels (printTime false)] with h; rw [h.ray])

lemma axis_beat :
    A true - A false - r₂ • drift (printTime false) ≺ₒ r₂ := by
  have g : A true - A false - r₂ • drift (printTime false) ≲ₒ (r₂)*(r₂) := by
    have f := Stocked.reg.advance (A false) (pole_aim (printTime false)).shell
      (printTime false) (printTime true)
    simp only [offset, add_sub_cancel_left] at f ⊢
    apply f.congr
    evt [travels (printTime false)] with h
    rw [h.ray, h.bearing, h.tangent]
  dominance only [g, tiny, step_pos]

/-! ## Reference flight -/

lemma aim_reference : Aim inkLaunchDir := shot.mono Print.unit

lemma aim : Aim inkDir := Stocked.reg.aim site aim_reference.shell (printTime false)

lemma hit : Ev (land stationI site inkLaunchDir (printTime false) = A false) := by
  evt [shot] with h
  have g := h.hit
  rw [← site_eq, ← gateTime_eq] at g
  exact g

lemma return_reference : Ev (
    land stationI (A false) inkDir gateTime = site ∧
    bearing stationI (A false) inkDir gateTime = inkLaunchDir) := by
  evt [hit,
    Stocked.reg.continue_land site aim_reference.shell (printTime false) (site 0),
    Stocked.reg.continue_bearing site aim_reference.shell (printTime false) (site 0),
    aim_reference.initial stationI site] with h x p a
  rw [h, land_self] at x
  rw [h, a] at p
  exact ⟨x, p⟩

lemma lead : (1 : ℋ ℝ) ≲ₒ printTime false - gateTime := by
  have a := Stocked.reg.land_along site aim_reference.shell (site 0) (printTime false)
  have g : A false - site ≲ₒ printTime false - gateTime :=
    a.congr (hit.mono fun h => by rw [h, land_self])
  vdom [g, off_axis (printTime false)]

lemma window : Ev (∀ i, printTime false ≤ printTime i ∧ gateTime < printTime i ∧
    printTime i - gateTime ≤ design.τ/4 ∧ printTime i ∈ Ioo 0 (Δ - 1)) := by
  have small : Ev (r₂ ≤ design.τ / 20) :=
    (cv_zero_iff.mpr tiny).ev (ge_mem_nhds (div_pos duration (by norm_num)))
  evt [shot, small, step_pos, Stocked.room, Stocked.period] with shot small p room e
  rw [gateTime_eq, ← e]
  intro i
  obtain ⟨lo, hi⟩ := shot.short
  have a : printTime false ≤ printTime i ∧ printTime i ≤ printTime false + r₂ := by
    cases i <;> simp [offset, p.le]
  refine ⟨a.1, ?_, ?_, room.window _ (abs_le.mpr ?_)⟩ <;> price only [a, lo, hi, small, p]

lemma span (i : ℋ Bool) : Span ordinary ((A i) 0) gateTime := by
  have e : Ev (|gateTime - (A i) 0| ≤ design.τ/4) := by
    evt [window] with w
    rw [clock, abs_sub_comm, abs_of_pos (sub_pos.mpr (w i).2.1)]
    exact (w i).2.2.1
  exact .short (by dominance only [e])

/-! ## Arbitrary requests -/

namespace Request
variable (i : ℋ Bool) {p : ℋ (X 3)} (hp : Ev (InkOK p))
include hp

omit [Stocked] in
lemma aim_face : Aim (face p) := hp.mono fun h => len_face h.1

omit [Stocked] in
lemma cap : face p - inkDir ≲ₒ r₂ := by
  have g : Ev (‖face p - inkDir‖ ≤ cluster ^ 3) :=
    hp.mono fun h => h.2
  dominance only [g, tiny]

lemma launch : land stationI (A i) (face p) gateTime - site ≲ₒ r₂ :=
  (Stocked.reg.land_lip aim.shell (aim_face hp).shell (span false)
    (axis_dom i) (cap hp)
    (show gateTime-gateTime ≲ₒ r₂ by vdom)).congr
    (return_reference.mono fun e => by rw [e.1])

lemma angle : bearing stationI (A i) (face p) gateTime - inkLaunchDir ≲ₒ r₂ :=
  (Stocked.reg.bearing_lip aim.shell (aim_face hp).shell (span false)
    (axis_dom i) (cap hp)
    (show gateTime-gateTime ≲ₒ r₂ by vdom)).congr
    (return_reference.mono fun e => by rw [e.2])

lemma sep : (1 : ℋ ℝ) ≲ₒ ‖face p - pole (printTime i)‖ := by
  let r : ℋ ℝ := ‖face p - pole (printTime i)‖
  have path : land stationI (A i) (face p) gateTime - axis gateTime ≲ₒ r :=
    (Stocked.reg.land_lip (pole_aim (printTime i)).shell (aim_face hp).shell (span i)
      (show A i - A i ≲ₒ r by vdom)
      (show face p - pole (printTime i) ≲ₒ r by unfold r; dominance only)
      (show gateTime-gateTime ≲ₒ r by vdom)).congr
      ((travels (printTime i)).mono fun h => by rw [h.ray])
  change (1 : ℋ ℝ) ≲ₒ r
  vdom [path, off_axis gateTime, launch i hp, tiny]

lemma pairs : (1 : ℋ ℝ) ≲ₒ coat stationI (A i) (face p) ⬝ᵥ drift (printTime i) := by
  have g := Stocked.reg.transverse (A i) (aim_face hp) (pole_aim _) (sep i hp)
  have e := travels (printTime i)
  have b : Ev (Kit.tangent stationI (A i) (pole (printTime i)) = drift (printTime i)) :=
    e.mono Travels.tangent
  evrw [b] at g
  exact g

lemma crosses {C : ℋ ℝ} (hc : Large C) :
    Ev (coat stationI (A i) p ⬝ᵥ drift (printTime i) ≤ -(C⁻¹ * len p)) := by
  have n := (travels (printTime i)).mono fun h => neg_nonneg.mpr (h.support (face p))
  evt [hc.lower (by dominance only [pairs i hp]) n] with l
  have e := cov_dil (stationI (A i)) 0 (len_nonneg p) (face p)
  rw [mul_zero, len_smul_face] at e
  rw [coat, e, smul_dotProduct, smul_eq_mul]
  unfold coat at l
  rw [mul_comm _ (len p), ← mul_neg]
  exact mul_le_mul_of_nonneg_left (by rwa [← neg_le_neg_iff, neg_neg]) (len_nonneg _)

lemma flows : Ev (∀ t, Flows stationI 0 (printTime i) t (X.tail (A i), p)) :=
  let ⟨_, g⟩ := Stocked.reg
  (g.and hp).mono fun h _ => h.1.flows _ _ h.2.1

lemma run_eq :
    Ev (∀ t, Kit.run stationI (A i) (face p) t =
      dflow stationI (printTime i) t (X.tail (A i), p)) := by
  evt [flows i hp] with f
  intro t
  rw [Kit.run, clock]
  exact (f t).dflow_dir

lemma place (t : ℋ ℝ) :
    Ev (land stationI (A i) (face p) t =
        X.cons t (flow stationI 0 gateTime t (dir (inkLaunch i p))).1) := by
  evt [flows i hp, run_eq i hp] with f r
  rw [land, r, ← (f gateTime).dflow_change (f t)]
  rfl

lemma brightness {C : ℋ ℝ} (hc : Large C) :
    Ev (freq (inkLaunch i p) ∈ Icc (C⁻¹ * len p) (C * len p)) := by
  have q := (aim_face hp).shell
  evt [hc.lower (Stocked.reg.charge_lo q (span i))
      ((Stocked.reg.charge_pos _ q _).mono fun h => h.le),
    hc.bound (Stocked.reg.charge_bound q (span i)), flows i hp] with lo hi f
  have g := f gateTime
  have e : charge stationI (A i) (face p) gateTime * len p = freq (inkLaunch i p) := by
    rw [charge, clock]
    change freq (flow _ _ _ _ (dir (X.tail (A i), p))) * _ = _
    rw [g.flow_dir, freq_dil g.factor_pos.le, g.freq_dflow, mul_one]
    exact g.freq_flow.symm
  rw [← e]
  exact ⟨mul_le_mul_of_nonneg_right lo (len_nonneg _),
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans hi) (len_nonneg _)⟩

lemma flight {C : ℋ ℝ} (hc : Large C) : Ev (InkFlight C i p) := by
  have r := step_pos.mono fun h => h.le
  evt [hc.upper (launch i hp) r, hc.upper (angle i hp) r, run_eq i hp, flows i hp,
    brightness i hp hc, crosses i hp hc] with x a e f high cross
  rw [land, e] at x
  rw [bearing, e] at a
  exact ⟨x, a, high, (f gateTime).flow_symm, cross⟩

end Request

lemma good : ∃ C : ℝ, 0 < C ∧ Ev (InkGood C) := by
  apply buffer (P := InkGood)
  intro C hc
  have f : Ev (∀ i p, InkOK p → InkFlight C i p) :=
    Ev.forall_iff.mpr fun i => Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun hp => Request.flight i hp hc
  evt [f, aim, window, shot,
    hc.lower lead (window.mono fun w => sub_nonneg.mpr (w false).2.1.le)] with f a w s l
  exact ⟨offset, fun i => ⟨l.trans (by gcongr; exact (w i).1), (w i).2.2.1⟩,
    fun i => (w i).2.2.2, s, a, f⟩

/-! ## Distinct print-time cones

Pair with a transported momentum. Were positions too close at
encounter time, orthogonality would persist to first order at the
print vertices; here their difference is transverse, as it's along
the axis rather than along either printing ray.
-/

lemma apart (p q : ℋ (X 3)) (t : ℋ ℝ)
    (hp : Ev (InkOK p)) (hq : Ev (InkOK q)) (ht : Ev (|t - gateTime| ≤ design.τ / 2)) :
    K.Lo 0
      ((flow stationI 0 gateTime t (dir (inkLaunch false p))).1 -
       (flow stationI 0 gateTime t (dir (inkLaunch true q))).1) := by
  have cap : face q - face p ≲ₒ r₂ := by
    vdom [Request.cap hp, Request.cap hq]
  have span' := (span false).trans (Span.short (s := gateTime) (t := t) (by dominance only [ht]))
  have g := (Request.aim_face hp).shell
  have contact := Stocked.reg.contact g span' tiny (axis_dom true) cap
    (show t - t ≲ₒ r₂ by vdom)
  by_contra too
  have near :
      land stationI (A true) (face q) t - land stationI (A false) (face p) t ≺ₒ r₂ := by
    evrw [Request.place false hp t, Request.place true hq t]
    unfold Strict
    simp only [← X.cons_sub, sub_self, X.norm_cons, norm_zero, max_eq_right (norm_nonneg _)]
    have mag : K.Lo 0 r₂ := by dominance only [cluster_mag]
    vdom [too, mag]

  have small := dot_strict (Stocked.reg.burden_bound g span') near
  have sq : r₂*r₂ ≺ₒ r₂ := by dominance only [tiny, step_pos]
  have zr : coat stationI (A false) (face p) ⬝ᵥ (A true - A false) ≺ₒ r₂ := by
    vdom [contact, small, sq]
  have bad := kill_coeff (Stocked.reg.coat_bound _ g) zr axis_beat (Request.pairs false hp)
  unfold Strict at bad
  exact bad (by dominance only)

end HouseInk
end

-- end internal

public theorem ink_good : Usually (∃ C : ℝ, 0 < C ∧ Ev (InkGood C)) := /-impl-/
  HouseInk.stocked.mono fun _ => HouseInk.good

open Ray

/-- Distinct-time print requests cannot meet in either short flight window. -/
public theorem ink_apart : Usually (
    ∀ (p q : ℋ (X 3)) (t : ℋ ℝ),
      Ev (InkOK p) → Ev (InkOK q) → Ev (|t - gateTime| ≤ design.τ / 2) →
      K.Lo 0
        ((flow stationI 0 gateTime t (dir (inkLaunch false p))).1 -
         (flow stationI 0 gateTime t (dir (inkLaunch true q))).1)) := /-impl-/
  HouseInk.stocked.mono fun _ => HouseInk.apart

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
