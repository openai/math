module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path.Helm
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvLip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Pole
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroSpeed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Margin.MacroMarginSat
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthPathRadiusAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.PathStepBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path.Strip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Transit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysCoarseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysKnots
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ChartFocus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Displacement
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWideAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthFocus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSpacious
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.LowContact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWindEpoch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI

/-!
# Detachment gate geometry

In aligned coordinates make a polyhedral variant of EPath's barrier.
* Stop at v ≥ −r^90 and all facets ± r^16 θᵢ + v ≤ r^31.
* Repulsion on lateral facets near that core: the derivative is
  strictly positive, in **all** directions. This uses the quadratic
  vertical angle gain. Thus entry from outside must be via a gate near
  v = −r^90.
* Near that gate, angles nearly aligned would imply a seam in an
  exclusion box: the same lateral width, vertical range down to
  −r^35, and a small momentum box. This propagates backwards step
  by step (given the previous seam is outside the core), and contains
  no eligible launch points.

`Guard`: single-step repulsion, up to `Pace.step`.
`Pilot`: full paths, including Transit frequency control; plan choices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path

set_option autoImplicit false
noncomputable section
open scoped Dominance Epoch EvRW Price VDom VPrice

open Ep (K)
open Ep.Bias (Desk)
open Run
open scoped Accelerate

-- Good epoch for gate and wedge estimates. The final construction will
-- also ask for clocks, Transit and step envelopes.

epoch_bundle Sky where
  winds := Ep.station_winds
  desk := Desk.usually
  contact := Ep.station_contact
  good_rates := Ep.rates_good
  strip := stripClear
  bounds := Ep.station_bounds
  ready := Ep.ready

attribute [local instance] Sky.bounds Sky.desk

namespace Guard

open Cyl Wedge Filter Topology Set
open Scan hiding rates
open Scan.Node
open Drop (Gate axisDir)
open Drop.Pole
open Ep (station rates cfg)

/-! ## Aligned coordinates -/

variable [Epoch]

abbrev φ [Cur] := station.orbit.phi
abbrev ψ [Cur] := station.orbit.psi
abbrev pos [Cur] (x : X 4) := X.tail (ψ x) - focus
abbrev v [Cur] (x : Node) := (pos x.pt) 0
abbrev θ [Cur] (x : Node) := X.tail (pos x.pt)

lemma many [Sky] : 100 ≤ cfg.N := le_trans (by decide) Sky.good_rates.many

theorem lens [Sky] : Lens φ ψ := by
  have level : (2 : ℕ∞) ≤ Station.nearLevel cfg := by
    norm_cast; unfold Station.nearLevel
    cases Sky.ready
    omega
  have drift (x : ℋ (X 4)) := Source.chart_drift (x := x)
    ((Ep.StationBounds.pose _).lower level) (Ep.StationBounds.pose_safe _)
  refine ⟨?_, fun x => (drift x).1, fun x => (drift x).2⟩
  evt [Sky.winds] with h
  have c := h.charted
  exact ⟨fun _ => (c.reg _ trivial).lower (by decide),
    fun _ => (c.inverse _ trivial).lower (by decide), c.time, c.left, c.right⟩

lemma psi_lip [Sky] (x y : ℋ (X 4)) : ordinary.Dom (dist (ψ x) (ψ y)) (dist x y) :=
  Desk.wedge.lip_stat_inv x y

lemma pos_lip [Sky] (x y : ℋ (X 4)) : ordinary.Dom (pos x - pos y) (dist x y) := by
  have h : ordinary.Dom (dist (pos x) (pos y)) (dist x y) := Desk.wedge.lip_stat_rel x y
  vdom [h]

/-!
### Momentum coordinates

With `x` a station ray node: `q` its aligned spatial momentum,
`U` its aligned unit direction, `P` its ratio chart near the axis.
Angle `A` by distance in that unit sphere.
-/
def q [Cur] (x : Node) := (Ray.cot ψ x.t x.z).2
def U [Cur] (x : Node) := Drop.Pole.unit (q x)
def P [Cur] (x : Node) := ratioP (q x)
def A [Cur] (x : Node) := dist (U x) south

variable {x y : ℋ Node}

lemma q_ne [Sky] (h : Ev x.ok) : Ev (q x ≠ 0) := by
  evt [lens.link, h] with g h
  exact (g.flip.chart _).cot_snd_ne (len_pos.mp h)

omit [Epoch] in
lemma dir_firm (h : Ev x.ok) : Firm x.dir := firm (h.mono len_dir)

lemma unit_eq [Sky] (x : ℋ Node) : Ev (U x = Drop.Pole.unit (pull φ (ψ x.pt) x.dir)) := by
  evt [lens.link] with g
  change _ = Drop.Pole.unit (pull _ _ (Drop.Pole.unit x.p))
  rw [unit_pull_unit]
  have h := g.flip.cot_pull x.pt (pull φ (ψ x.pt) x.p)
  rw [g.flip.inverse] at h
  have t : X.tail x.pt = x.x := X.tail_cons _ _
  rw [t] at h
  have u := congrArg (fun z => Drop.Pole.unit z.2) h
  exact u

lemma axis [Sky] (h : Ev x.ok) : ordinary.Dom (A x) (dist x.dir (axisDir x.pt)) := by
  have eq : Ev (Drop.Pole.unit (pull φ (ψ x.pt) (axisDir x.pt)) = south) := by
    evrw [station_axis (x := x.pt) (lens.link.mono (fun g => (g.back _).diff (by decide)))]
    evt [lens.link] with g
    change Drop.Pole.unit (pull _ _ (Drop.Pole.unit (pull ψ _ south))) = _
    rw [unit_pull_unit, g.flip.undo, Drop.Pole.unit, south_len, inv_one, one_smul]
  unfold A
  vdom [eq, unit_eq x, lens.gap (dir_firm h) (ψ x.pt) (axisDir x.pt)]

lemma lip [Sky] (h : Ev x.ok) (y : ℋ Node) : ordinary.Dom (dist (U x) (U y)) (x.gap y) := by
  evrw [unit_eq x, unit_eq y]
  vdom [lens.turn (dir_firm h) (ψ x.pt) φ (ψ y.pt),
    lens.gap (dir_firm h) (ψ y.pt) y.dir,
    lens.matrix_lip (ψ x.pt) (ψ y.pt), psi_lip x.pt y.pt,
    Ev.all (dist_pt_le_gap (x := x) (y := y)), Ev.all (dist_dir_le_gap (x := x) (y := y))]

omit [Epoch] in
lemma ratio_repr (w : X 3) (hw : w 0 < 0) :
    Drop.Pole.unit w = Drop.Pole.unit (X.cons (-1) (-ratioP w)) := by
  rw [← unit_smul w (neg_pos.mpr (inv_neg''.mpr hw))]
  congr 1
  funext i
  cases i using Fin.cases
  · simp [hw.ne]
  · simp only [Pi.smul_apply, smul_eq_mul, X.cons_succ, neg_mul]; rfl

lemma angle_le (h : Ev (q x 0 < 0)) : ordinary.Dom (A x) ‖P x‖ := by
  have u := unit_lip south_firm (X.cons (-1) (-(P x)))
  rw [show Drop.Pole.unit south = south by simp [Drop.Pole.unit, south_len]] at u
  simp only [show south = X.cons (-1) 0 from rfl, ← X.cons_sub, zero_sub, neg_neg, sub_self,
    X.norm_cons, norm_zero, max_eq_right (norm_nonneg _)] at u
  unfold A U P
  evrw [h.mono fun n => ratio_repr (q x) n]
  simp only [dist_comm _ south, dist_eq_norm]
  exact u.norm

lemma U_P [Cur] (x) : ratioP (U x) = P x := by
  unfold ratioP U P Drop.Pole.unit
  rcases eq_or_ne (q x) 0 with h | h
  · simp [h, ratioP]
  simp only [Pi.smul_apply, smul_eq_mul, mul_inv_rev, inv_inv]
  rw [show X.tail (_ • q x) = (len (q x))⁻¹ • X.tail (q x) from rfl, smul_smul,
    mul_assoc, mul_inv_cancel₀ (len_pos.mpr h).ne', mul_one]
  rfl

omit [Epoch] in
lemma ratio_smooth {w : X 3} (h : w 0 < 0) : ContDiffAt ℝ 1 ratioP w :=
  ((contDiff_apply ℝ ℝ 0).contDiffAt.inv h.ne).smul ((X.tailL 2).contDiff.contDiffAt)

omit [Epoch] in
lemma P_lip {a b : ℋ (X 3)}
    (ha : ¬ ordinary.Dom (1 : ℋ ℝ) (dist a south))
    (hb : ¬ ordinary.Dom (1 : ℋ ℝ) (dist b south)) :
    ordinary.Dom (dist (ratioP a) (ratioP b)) (dist a b) := by
  simp only [dist_eq_norm] at *
  apply Gauge.Dom.norm
  exact dom_post_cv (ratio_smooth (by simp [south]))
    (tendsto_sub_nhds_zero_iff.mp (cv_zero_iff.mpr ha))
    (tendsto_sub_nhds_zero_iff.mp (cv_zero_iff.mpr hb))

abbrev Thin (x : ℋ Node) : Prop := ¬ ordinary.Dom (1 : ℋ ℝ) (A x)

lemma ratio_le (h : Thin x) : ordinary.Dom ‖P x‖ (A x) := by
  simpa only [U_P, show ratioP south = 0 by simp [south, ratioP], dist_zero_right, A] using
    (P_lip (a := U x) (b := south) h (by simp only [dist_self]; dominance only))

lemma neg (h : Thin x) : Ev (q x 0 < 0) := by
  unfold Thin A at h
  have b : Ev (U x 0 < 0) := by vdom [h, Ev.all (show south 0 = -1 from rfl)]
  unfold U Drop.Pole.unit at b
  evt [b]
  exact lt_of_not_ge fun a => not_le_of_gt b (mul_nonneg (inv_nonneg.mpr (len_nonneg _)) a)

/-! ## Dynamics in aligned coordinates -/

omit [Epoch] in
lemma rhs_congr {a b : X 4 → Mat 4} {t : ℝ} {z : Ray.Phase 3}
    (h : a =ᶠ[𝓝 (Ray.event t z)] b) :
    Ray.rhs a 0 t z = Ray.rhs b 0 t z := by
  have c : Continuous (Ray.event t : Ray.Phase 3 → _) :=
    (X.consEquiv 3).continuous.comp (continuous_const.prodMk continuous_fst)
  have e : Ray.H a 0 t =ᶠ[𝓝 z] Ray.H b 0 t :=
    (c.continuousAt.eventually h).mono fun u he => by rw [Ray.H, he]; rfl
  simp only [Ray.rhs, Ray.hamil, pd, e.fderiv_eq]

abbrev g [Cur] := station.orbit.aligned

/-- Near the focus we can change coordinates for the ODE:
the wide and actual station metrics agree there. -/
lemma rhs_map [Sky] (hx : Ev x.ok) (hp : Ev (‖pos x.pt‖ ≤ 0.01)) : Ev (
    fderiv ℝ (Function.uncurry (Ray.cot ψ)) x (1, Ray.rhs R.scene.g 0 x.t x.z) =
      Ray.rhs g 0 x.t (Ray.cot ψ x.t x.z)) := by
  evt [lens.link, Sky.winds, hx, hp] with l h hx hp
  have ew : pullMetric ψ g = station.G .inner := by
    funext y
    change pullMetric ψ (pullMetric φ _) y = _
    rw [← pullMetric_comp _ ((l.smooth _).diff (by decide)) ((l.back _).diff (by decide)),
      show φ ∘ ψ = id from funext l.right, pullMetric_id]
    rfl
  have cabin : rad (ψ x.pt) ≤ 0.5 := by
    unfold pos at hp
    vprice only [hp, rad_sub_focus (ψ x.pt)]
  have cabin' : rad x.pt ≤ 0.5 := by
    rw [← l.right x.pt]
    exact (Source.chart_mem_tube (h.valid _) (by norm_num)).mpr cabin
  have hr : rad x.pt < 1 := cabin'.trans_lt (by norm_num)
  have n : tube 1 ∈ 𝓝 x.pt := by
    rw [← mem_interior_iff_mem_nhds, tube_interior]; exact hr
  have u : R.scene.g =ᶠ[𝓝 (Ray.event x.t x.z)] pullMetric ψ g := by
    rw [ew]
    exact mem_of_superset n (CoreModel.wide_eq h.opt.good h.opt.pos h.opt.periodic .inner)
  rw [rhs_congr u]
  refine (l.flip.chart _).rhs_null ?_ (ok_iff.mp hx)
  have b := h.aligned_temporal (ψ x.pt) (cabin.trans (by norm_num))
  refine ⟨b.smooth.lower ?_, b.eventually_temporal⟩
  exact_mod_cast show 1 ≤ 8 * cfg.N by have := many; omega

abbrev go [Cur] (x : Node) (t : ℝ) := flow R.scene.g t x

def f [Cur] (x : Node) := Ray.rhs g 0 x.t (Ray.cot ψ x.t x.z)

lemma go_ok [Sky] (hx : Ev x.ok) (t : ℋ ℝ) : Ev (go x t).ok := by
  obtain ⟨_, h⟩ := Ep.StationBounds.wide_regular .inner
  evt [hx, h]
  exact flow_ok h hx

/-- Derivative after the coordinate change; `t` is target time. -/
lemma deriv [Sky] {t : ℋ ℝ} (hx : Ev x.ok) (hp : Ev (‖pos (go x t).pt‖ ≤ 0.01)) : Ev (
    HasDerivAt (fun u => pos (go x u).pt) (f (go x t)).1 t ∧
    HasDerivAt (fun u => q (go x u)) (f (go x t)).2 t) := by
  obtain ⟨C, h⟩ := Ep.StationBounds.wide_regular .inner
  evt [hx, h, rhs_map (go_ok hx t) hp, lens.link] with hx h e l
  change Ray.Regular R.scene.g C at h
  have d : HasDerivAt (go x)
      (1, Ray.rhs R.scene.g 0 (go x t).t (go x t).z) t :=
    (hasDerivAt_id' t).prodMk (flows h hx t).hasDerivAt
  have c : DifferentiableAt ℝ (Function.uncurry (Ray.cot ψ)) (go x t) :=
    (l.flip.chart _).cot_reg.diff le_rfl
  have a := c.hasFDerivAt.comp_hasDerivAt t d
  rw [e] at a
  exact ⟨a.fst.sub_const focus, a.snd⟩

lemma contact [Sky] (hx : Ev x.ok) (hp : Ev (‖pos x.pt‖ ≤ 0.01)) :
    ∃ C > 0, Ev (ContactBounds cfg.N rates C (v x) (θ x) (q x) (f x)) := by
  obtain ⟨C, c, h⟩ := Sky.contact
  refine ⟨C, c, ?_⟩
  evt [hp, h, q_ne hx] with hp h n
  have a := h x.t (pos x.pt) hp (q x) n
  simpa only [pos, add_sub_cancel] using! a

lemma κ_pos [Sky] : 0 < rates.κ := Sky.good_rates.pos

lemma b_gap [Sky] (i : Fin 2) : rates.b i ∈ Ioo 0 rates.κ := by
  obtain ⟨l, u⟩ := Sky.good_rates.weights i
  change 0 < rates.b i / rates.κ at l
  change rates.b i / rates.κ < _ at u
  constructor
  · simpa only [zero_mul] using (lt_div_iff₀ κ_pos).mp l
  · linarith only [(div_lt_iff₀ κ_pos).mp u, κ_pos]

/-! ## Barrier scales and facet tests -/

lemma pos_norm (x : ℋ Node) : Ev (‖pos x.pt‖ = max |v x| ‖θ x‖) := by
  evt []
  conv_lhs => rw [← X.cons_tail (pos x.pt), X.norm_cons]
  rfl

abbrev Side := Fin 2 × Bool
def sign (i : Side) : ℝ := if i.2 then 1 else -1

omit [Epoch] in
lemma signed_error (i : Side) {w : X 2} {a : ℝ} (h : ‖w‖ ≤ a) :
    -a ≤ sign i * w i.1 := by
  unfold sign; split <;> vprice only [h]

omit [Epoch] in
lemma facets (w : X 2) (a : ℝ) :
    (∀ i : Side, sign i * w i.1 ≤ a) ↔ ‖w‖ ≤ a := by
  constructor
  · intro h
    have g (j) : ‖w j‖ ≤ a := by
      have p : 1 * w j ≤ a := h (j, true)
      have m : -1 * w j ≤ a := h (j, false)
      price only [p, m]
    exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (g 0))).mpr g
  · intro h i
    unfold sign
    split <;> vprice only [h]

/-- Barrier scale. Here it need only be infinitesimal. -/
structure Caliber where
  r : ℋ ℝ
  positive : Ev (0 < r)
  small : ¬ ordinary.Dom (1 : ℋ ℝ) r

namespace Caliber
variable (w : Caliber)

omit [Epoch] in
lemma cash : Ev (0 < w.r) ∧ ¬ ordinary.Dom (1 : ℋ ℝ) w.r := ⟨w.positive, w.small⟩

def facet [Cur] (i : Side) (x : Node) : ℝ :=
  v x + sign i * (w.r^16 * θ x i.1)

def Wall [Cur] (x : Node) : Prop :=
  v x + w.r^16 * ‖θ x‖ ≤ w.r^31

lemma wall [Cur] (x) : w.Wall x ↔ ∀ i, w.facet i x ≤ w.r^31 := by
  unfold Wall facet
  simp only [← le_sub_iff_add_le']
  rw [show w.r^16 * ‖θ x‖ = ‖w.r^16 • θ x‖ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ w.r ^16)], ← facets]
  rfl

/-- Position constraint covering the core and exclusion box. -/
def Net (x : ℋ Node) : Prop :=
  Ev (-(w.r^35) ≤ v x ∧ w.Wall x)

/-- Looser zone; holds even during any step reaching the net. -/
structure Zone (x : ℋ Node) : Prop where
  low : Ev (-(w.r^34) ≤ v x)
  size : Ev (|v x| ≤ w.r^30)
  width : Ev (‖θ x‖ ≤ w.r^14)

lemma site (z : w.Zone x) : Ev (‖pos x.pt‖ ≤ 0.01) := by
  vdom +npow [pos_norm x, z.size, z.width, w.cash]

lemma high [Sky] (z : w.Zone x) : Ev (‖θ x‖^(cfg.N+1) ≤ w.r^41) := by
  have h : Ev (‖θ x‖^3 ≤ w.r^41 ∧ ‖θ x‖ ≤ 1) := by
    vdom +npow [z.width, w.cash]
  evt [h]
  exact le_trans (pow_le_pow_of_le_one (by positivity) h.2 (by have := many; omega)) h.1

def dv [Cur] (x : Node) := (f x).1 0
def dθ [Cur] (x : Node) := X.tail (f x).1
def dP [Cur] (x : Node) := fderiv ℝ ratioP (q x) (f x).2
def slope [Cur] (i : Side) (x : Node) :=
  dv x + sign i * (w.r^16 * dθ x i.1)

/-- Lateral face. The linearization gives `b * facet + (κ-b)*v`.
Since `0 < b < κ` and `v` has the right sign up to tiny errors,
we have slack of order `r^31`. Crucially this works for *all*
momenta: the angular cross term `O(r^16 * angle)` is paid for
by that slack and the angle-square gain of the vertical estimate. -/
lemma facet_growth [Sky] (i : Side) (z : w.Zone x) (hx : Ev x.ok)
    (level : Ev (w.r^31/2 ≤ w.facet i x)) : Ev (w.r^36 ≤ w.slope i x) := by
  obtain ⟨C, c, h⟩ := contact hx (w.site z)
  let a : ℋ ℝ := axisAngle (q x)
  let b := rates.b i.1
  have bp : 0 < b := (b_gap i.1).1
  have slack : 0 < rates.κ - b := sub_pos.mpr (b_gap i.1).2
  let E : ℋ ℝ := C * (|v x| * (|v x| + ‖θ x‖) + ‖θ x‖^(cfg.N+1))
  let F : ℋ ℝ := C * (|v x| + ‖θ x‖^(cfg.N+1) + a)
  have budget : Ev (
      E + w.r^16 * F + (rates.κ-b)*w.r^34 + w.r^36 ≤ b * w.r^31/2 + a^2/C) := by
    unfold E F
    dominance only [w.small, w.positive, z.size, z.width, w.high z, bp, c]
  evt [h, level, budget, z.low] with h level budget low
  have ang : -F ≤ sign i * (dθ x i.1 - b * θ x i.1) := signed_error i h.angular
  have vertical : a^2/C - E ≤ dv x - rates.κ * v x := h.lower
  unfold facet at level
  unfold slope
  linear_combination budget + b*level + (rates.κ-b)*low + w.r^16*ang + vertical

/-- Narrow angular regime. -/
abbrev Narrow (x : ℋ Node) := ordinary.Dom (A x) (w.r^22)

lemma thin (h : w.Narrow x) : Thin x := by
  unfold Thin
  unfold Narrow at h
  dominance only [h, w.small]

lemma signed (h : w.Narrow x) : Ev (q x 0 < 0) := neg (w.thin h)

lemma hinged (h : w.Narrow x) : ordinary.Dom ‖P x‖ (w.r^22) := by
  have a := ratio_le (w.thin h)
  unfold Narrow at h
  dominance only [h, a]

/-- Base face. Now working only in a narrow sector; the angle error,
quadratic here, is cheap. -/
lemma lower_growth [Sky] (z : w.Zone x) (hx : Ev x.ok) (n : w.Narrow x)
    (lv : Ev (w.r^35/2 ≤ -(v x))) : Ev (w.r^36 ≤ -(dv x)) := by
  obtain ⟨C, c, h⟩ := contact hx (w.site z)
  let E : ℋ ℝ := C * ((A x)^2 + |v x| * (|v x| + ‖θ x‖) + ‖θ x‖^(cfg.N+1))
  have budget : Ev (E + w.r^36 ≤ rates.κ * (w.r^35/2)) := by
    unfold E
    unfold Narrow at n
    dominance only [w.small, w.positive, z.size, z.width, w.high z, n, κ_pos]
  evt [h, budget, lv]
  have := κ_pos
  have upper : dv x - rates.κ * v x ≤ E := h.upper
  linear_combination budget + upper + rates.κ * lv

/-- Momentum face. The linearization rate here is also strictly positive. -/
lemma ratio_growth [Sky] (i : Side) (z : w.Zone x) (hx : Ev x.ok) (n : w.Narrow x)
    (lv : Ev (w.r^22/2 ≤ sign i * P x i.1)) :
    Ev (w.r^36 ≤ sign i * dP x i.1) := by
  obtain ⟨C, c, h⟩ := contact hx (w.site z)
  have hP := w.hinged n
  let k := rates.κ - rates.b i.1
  have kp : 0 < k := sub_pos.mpr (b_gap i.1).2
  let E : ℋ ℝ := C * (|v x| + ‖θ x‖^2 + ‖P x‖^2)
  have budget : Ev (E + w.r^36 ≤ k * (w.r^22/2)) := by
    unfold E
    dominance only [w.small, w.positive, z.size, z.width, hP, kp]
  have un : Ev (‖P x‖ ≤ 1) := by dominance only [w.small, hP]
  evt [h, budget, lv, w.signed n, un] with h budget lv q un
  have a : -E ≤ sign i * (dP x i.1 - k * P x i.1) := by
    unfold k
    rw [sub_mul]
    exact signed_error i (h.ratio q un)
  linear_combination budget + k * lv + a

/-! ## Face growth tests

Test a single face. To propagate a box backwards through a step
we'll need strict forward growth on any face whose constraint is
violated at the earlier endpoint. We'll know constraints at the
later endpoint; this suffices to keep the whole step in the growth
zone for such a test.
-/

/-- Tests for stepwise propagation. Only lateral tests through events. -/
inductive Face where
  | side (i : Side)
  | base
  | pole (i : Side)

def Lateral : Face → Prop
  | .side _ => True
  | _ => False

def test [Cur] (j : Face) (x : Node) :=
  match j with
  | .side i => w.facet i x
  | .base => -v x
  | .pole i => sign i * P x i.1

def bar [Cur] (j : Face) :=
  match j with
  | .side _ => w.r^31
  | .base => w.r^35
  | .pole _ => w.r^22

omit [Epoch] in
lemma bar_lo (j : Face) : Ev (w.r^36 ≤ w.bar j) := by
  cases j <;> unfold bar <;> dsimp only <;> dominance only [w.positive, w.small]

/-- Narrow angle if needed. -/
def Visible (j : Face) (x : ℋ Node) := ¬ Lateral j → w.Narrow x

/-- Local derivative bound on a free flight. -/
lemma grows [Sky] {j : Face} {t : ℋ ℝ} (hx : Ev x.ok)
    (z : w.Zone (go x t)) (n : w.Visible j (go x t))
    (lv : Ev (w.bar j /2 ≤ w.test j (go x t))) : Ev (
      ∃ b, HasDerivAt (fun u => w.test j (go x u)) b t ∧ w.r^36 ≤ b) := by
  have d := deriv hx (w.site z)
  have ok := go_ok hx t
  cases j with
  | side i =>
    evt [d, w.facet_growth i z ok lv] with d g
    have a := hasDerivAt_pi.mp d.1
    exact ⟨_, (a 0).add (((a i.1.succ).const_mul _).const_mul _), g⟩
  | base =>
    evt [d, w.lower_growth z ok (n id) lv] with d a
    exact ⟨_, (hasDerivAt_pi.mp d.1 0).neg, a⟩
  | pole i =>
    evt [d, w.ratio_growth i z ok (n id) lv, w.signed (n id)] with d a u
    have f := ((ratio_smooth u).differentiableAt (by simp)).hasFDerivAt
    have fp := f.comp_hasDerivAt t d.2
    exact ⟨_, (hasDerivAt_pi.mp fp i.1).const_mul _, a⟩

/-- Connectivity relevant for a face, across short pieces.
Momentum control is needed only for non-lateral tests. -/
structure Close (j : Face) (x y : ℋ Node) (a : ℋ ℝ) : Prop where
  pos : ordinary.Dom (dist x.pt y.pt) a
  ang : ¬ Lateral j → ordinary.Dom (dist (U x) (U y)) a

variable {j : Face} {z : ℋ Node} {a : ℋ ℝ}

lemma Close.symm (h : Close j x y a) : Close j y x a where
  pos := by vdom [h.pos]
  ang l := by vdom [h.ang l]

lemma Close.trans (h : Close j x y a) (k : Close j y z a) : Close j x z a where
  pos := by vdom [h.pos, k.pos]
  ang l := by vdom [h.ang l, k.ang l]

lemma Close.mono (h : Close j x y a) {b : ℋ ℝ} (k : ordinary.Dom a b) :
    Close j x y b where
  pos := h.pos.trans k
  ang l := (h.ang l).trans k

lemma Close.of_gap [Sky] (hx : Ev x.ok) (g : ordinary.Dom (x.gap y) a) : Close j x y a where
  pos := by vdom [g, Ev.all (dist_pt_le_gap (x := x) (y := y))]
  ang _ := by vdom [g, lip hx y]

lemma transfer (h : Close j x y (w.r^100)) (s : w.Visible j x) : w.Visible j y := by
  intro l
  have n := s l
  unfold Narrow A at *
  vdom +npow [h.ang l, n, w.cash]

lemma pos_move [Sky] (h : ordinary.Dom (dist x.pt y.pt) a) :
    ordinary.Dom (v x - v y) a ∧ ordinary.Dom (θ x - θ y) a := by
  unfold v θ
  have z := pos_lip x.pt y.pt
  have e : Ev (‖X.tail (pos x.pt) - X.tail (pos y.pt)‖ ≤ ‖pos x.pt - pos y.pt‖) :=
    Ev.all (X.norm_tail_le (pos x.pt - pos y.pt))
  constructor <;> vdom [h, z, e]

lemma move [Sky] (h : Close j x y a) (nx : w.Visible j x) (ny : w.Visible j y) :
    ordinary.Dom (w.test j x - w.test j y) a := by
  cases j with
  | side i =>
    simp only [test, facet]
    conv_lhs => intro c; rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
    have ux : ordinary.Dom (θ x i.1 - θ y i.1) a := by vdom [(pos_move h.pos).2]
    dominance only [ux, (pos_move h.pos).1, w.small]
  | base =>
    simp only [test]
    vdom [pos_move h.pos]
  | pole i =>
    have u := P_lip (a := U x) (b := U y) (w.thin (nx id)) (w.thin (ny id))
    simp only [U_P] at u
    simp only [test, ← mul_sub]
    vdom [h.ang id, u]

lemma shape (n : w.Net x) :
    Ev (v x ≤ w.r^31 ∧ ‖θ x‖ ≤ w.r^14/2) := by
  unfold Net Wall at n
  vdom +npow [n, w.cash]

lemma zone [Sky] (n : w.Net x) (h : ordinary.Dom (dist x.pt y.pt) (w.r^100)) :
    w.Zone y := by
  have u := w.shape n
  unfold Net at n
  have v : Ev (-(w.r^34) ≤ v y ∧ |v y| ≤ w.r^30 ∧ ‖θ y‖ ≤ w.r^14) := by
    vdom +npow [n.mono And.left, u, w.cash, pos_move h]
  simp only [Ev.and_iff] at v
  exact ⟨v.1, v.2.1, v.2.2⟩

/-- Growth context at any nearby point of a step being tested for a crossing. -/
def TestAt (j : Face) (x : ℋ Node) :=
  ∀ y : ℋ Node, Close j x y (w.r^100) →
    w.Zone y ∧ w.Visible j y ∧ Ev (w.bar j /2 ≤ w.test j y)

lemma transmit (t : w.TestAt j x) (h : Close j x y (w.r^100)) : w.TestAt j y :=
  fun z g => t z (h.trans g)

lemma challenge [Sky] (h : Close j x y (w.r^100))
    (n : w.Net y) (s : w.Visible j y)
    (l : Ev (w.bar j ≤ w.test j x)) :
    w.TestAt j x := by
  intro z g
  have sx := w.transfer h.symm s
  have sz := w.transfer g sx
  refine ⟨w.zone n (h.symm.trans g).pos, sz, ?_⟩
  vdom +npow [l, w.move g sx sz, w.bar_lo j, w.cash]

omit [Epoch] in
lemma integral {f : ℝ → ℝ} {a b l : ℝ} (h : a ≤ b)
    (d : ∀ t ∈ Icc a b, ∃ p, HasDerivAt f p t ∧ l ≤ p) :
    l * (b-a) ≤ f b - f a := by
  choose! p hp hl using d
  obtain ⟨r, hr, eq⟩ := mvt_Icc_within h fun u hu => (hp u hu).hasDerivWithinAt
  exact (mul_le_mul_of_nonneg_right (hl r hr) (sub_nonneg.mpr h)).trans eq.ge

lemma close_go [Sky] (hx : Ev x.ok) (t : ℋ ℝ) :
    Close j x (go x t) (t-x.t) := by
  obtain ⟨C, h⟩ := Ep.StationBounds.wide_regular .inner
  obtain ⟨B, b, f⟩ := flow_bound C
  have a : Ev (x.gap (go x t) ≤ B * |t-x.t|) := by
    evt [hx, h]
    exact f h hx t
  refine Close.of_gap hx ?_
  have nn : Ev (0 ≤ x.gap (go x t)) := Ev.all dist_nonneg
  dominance only [a, nn, b]

/-! ## Repulsion through a short step -/

def score [Cur] (j : Face) (x : Node) :=
  w.test j x - w.r^36 * x.t

lemma score_sub [Cur] (j : Face) (x y : Node) :
    w.score j x - w.score j y =
      w.test j x - w.test j y + w.r^36 * (y.t-x.t) := by unfold score; ring

/-- Leg for growth testing: short in all relevant variables and,
in a growth zone, `test` at least keeps pace (score doesn't decrease),
up to `O(fuzz)`. -/
structure Leg (j : Face) (x y : ℋ Node) : Prop where
  near : Close j x y (w.r^100)
  growth : w.TestAt j x → ordinary.Dom (max 0 (w.score j x - w.score j y)) fuzz

lemma Leg.trans {w : Caliber} (h : w.Leg j x y) (k : w.Leg j y z) : w.Leg j x z where
  near := h.near.trans k.near
  growth t := by vdom [h.growth t, k.growth (w.transmit t h.near)]

structure Pace (w : Caliber) (c : Clock) : Prop where
  short : Ev (c.d ≤ w.r^100)
  tiny : Ev (0 ≤ fuzz ∧ fuzz ≤ w.r^100*c.d)

namespace Pace
variable {w} {c : Clock} (p : Pace w c)
include p

lemma fz : ordinary.Dom fuzz (w.r^100) := by
  dominance only [w.small, p.tiny.mono And.left, p.tiny.mono And.right, c.eventual, p.short]

lemma bump [Sky] (h : Close j x y fuzz) : w.Leg j x y := by
  have a := h.mono p.fz
  refine ⟨a, fun t => ?_⟩
  have sx := (t x (a.trans a.symm)).2.1
  have time : ordinary.Dom (y.t - x.t) fuzz := by
    change ordinary.Dom (y.pt 0 - x.pt 0) fuzz
    vdom [h.pos]
  simp only [score_sub]
  vdom +npow [time, w.move h sx (t y a).2.1, w.small]

lemma exact_arc [Sky] (ok : Ev x.ok) {u : ℋ ℝ}
    (time : Ev (-fuzz ≤ u - x.t ∧ u - x.t ≤ 2*c.d)) :
    w.Leg j x (go x u) := by
  by_cases fwd : Ev (x.t ≤ u)
  case neg =>
    exact p.bump ((close_go ok u).mono (by vdom [time, fwd]))
  have dt : ordinary.Dom (u-x.t) (w.r^100) := by vdom [time, p.fz, p.short, c.eventual]
  refine ⟨(close_go ok u).mono dt, fun t => ?_⟩
  have derivs : Ev (∀ r ∈ Icc x.t u,
      ∃ b, HasDerivAt (fun s => w.test j (go x s)) b r ∧ w.r^36 ≤ b) := by
    refine Ev.forall_imp.mpr fun r hr => ?_
    obtain ⟨z, n, l⟩ := t _ ((close_go ok r).mono (by vdom [dt, hr]))
    exact w.grows ok z n l
  have zero : Ev (w.score j x - w.score j (go x u) ≤ 0) := by
    evt [derivs, fwd]
    have a := integral (f := fun s => w.test j (go x s)) fwd derivs
    simp only [go, flow_refl] at a
    rw [score_sub]
    change _ + w.r^36 * (u-x.t) ≤ 0
    exact (add_le_add_right a _).trans (by simp [go])
  vdom [zero]

lemma glide [Sky] {C : ℝ} (h : Ev (Glance R.scene C c.d fuzz x y)) :
    w.Leg j x y := by
  have ok := h.mono (·.left)
  apply (p.exact_arc ok (h.mono fun g => ⟨g.forward, g.duration⟩)).trans
  refine p.bump (Close.of_gap (go_ok ok _) ?_)
  have e : Ev (0 ≤ (go x y.t).gap y ∧ (go x y.t).gap y ≤ fuzz) :=
    h.mono fun g => ⟨dist_nonneg, g.gap⟩
  vdom [e]

/-- A face upper bound propagates backwards through a step.
Indeed, in case of a crossing we'd have strict growth by the
duration lower bound (`fuzz` errors are much smaller). -/
lemma preserve [Sky] (leg : w.Leg j x y) (sep : Ev (Run.Sep c.d x.t y.t))
    (n : w.Net y) (vis : w.Visible j y)
    (up : Ev (w.test j y ≤ w.bar j)) : Ev (w.test j x ≤ w.bar j) := by
  by_contra k
  have low : Ev (w.bar j ≤ w.test j x) := by vdom [k]
  have g := leg.growth (w.challenge leg.near n vis low)
  simp only [score_sub] at g
  have bad : ordinary.Dom (w.r^36 * (y.t-x.t)) fuzz := by
    vdom [g, low, up, sep.mono And.left, c.eventual]
  dominance only [bad, c.eventual, sep.mono And.left, p.tiny.mono And.left,
    p.tiny.mono And.right, w.positive, w.small]

variable {C : ℝ} {b : ℋ Bool}

/-- Across any events: lateral tests only. -/
lemma lateral [Sky] (s : Ev (Envelope c R C b x y)) (side : Lateral j) : w.Leg j x y := by
  rcases Ev.or_iff.mp (s.mono Envelope.step) with glide | two
  · exact p.glide glide
  obtain ⟨u, h⟩ := Ev.exists_iff.mp two
  obtain ⟨v, h⟩ := Ev.exists_iff.mp h
  have jump := h.mono (·.2.2.1)
  have e : Close j u v fuzz := ⟨by vdom [jump], fun k => (k side).elim⟩
  exact ((p.glide (h.mono And.left)).trans (p.bump e)).trans (p.glide (h.mono (·.2.1)))

lemma back [Sky] (s : Ev (Envelope c R C b x y)) (sep : Ev (Run.Sep c.d x.t y.t))
    (n : w.Net y) : Ev (w.Wall x) := by
  simp only [wall]
  apply eventually_all.mpr
  intro i
  refine p.preserve (j := .side i) (p.lateral s trivial) sep n (fun k => (k trivial).elim) ?_
  unfold Net at n
  exact n.mono fun h => ((w.wall y).mp h.2 i)

end Pace

/-! ## Backwards exclusion and gate test -/

def Core [Cur] (x : Node) := w.Wall x ∧ -(w.r^90) ≤ v x

/-- The backwards exclusion box. -/
def Box [Cur] (x : Node) :=
  w.Wall x ∧ v x ∈ Icc (-(w.r^35)) (-(w.r^90)/2) ∧ q x 0 < 0 ∧ ‖P x‖ ≤ w.r^22

lemma bend_ruling [Sky] : Ev (∀ b ∈ R.scene.bends, ∃ l ∈ R.rulings,
    ∃ t ∈ l.times, b.pt = l.pt t) := by
  obtain ⟨_, a⟩ := Desk.space.atlas
  evt [a]
  intro b hb
  obtain ⟨m, h, rfl⟩ := Ep.mem_bends.mp hb
  have f := a.flight (c := .rule m) h
  exact ⟨m.ruling R, Region.mem_rulings.mpr ⟨m, h, rfl⟩, _, f.has.1, f.base.symm⟩

lemma net_core (b : Ev (w.Core x)) : w.Net x := by
  have k : Ev (w.r^90 ≤ w.r^35) := by dominance only [w.small, w.positive]
  unfold Net
  evt [k, b]
  exact ⟨(neg_le_neg k).trans b.2, b.1⟩

lemma net_box (b : Ev (w.Box x)) : w.Net x :=
  b.mono fun e => ⟨e.2.1.1, e.1⟩

namespace Pace
variable {w} {c : Clock} (p : Pace w c) {C : ℝ} {tag : ℋ Bool}
include p

lemma front [Sky] (s : Ev (Envelope c R C tag x y)) (sep : Ev (Run.Sep c.d x.t y.t))
    (h : Ev (¬ w.Core x)) (n : w.Net y) :
    Ev (v x < -(w.r^90)) := by
  evt [h, p.back s sep n] with h b
  exact lt_of_not_ge fun k => h ⟨b, k⟩

/-- Below the tails, ruling clearance precludes events. -/
lemma no_split [Sky] (s : Ev (Envelope c R C tag x y)) (h : Ev (y.pt ∈ Path.strip w.r)) :
    Ev (Glance R.scene C c.d fuzz x y) := by
  have cost : Ev (C*c.d + fuzz < w.r^92) := by
    dominance only [w.small, w.positive, p.fz, p.short, c.eventual]
  have f := Sky.strip w.r w.positive w.small
  evt [s, h, f, cost, bend_ruling] with s h f cost axis
  rcases s.step with g | ⟨_, v, _, g, _, event⟩
  · exact g
  have near : ∃ l ∈ R.rulings, ∃ t ∈ l.times, dist v.pt (l.pt t) ≤ fuzz := by
    rcases event with ⟨z, turn, -⟩ | ⟨_, _, l, h, t, s, _, j, _⟩
    · obtain ⟨l, a, t, b, e⟩ := axis z turn.mem
      exact ⟨l, a, t, b, e ▸ turn.right_pt⟩
    · exact ⟨l, h, t, s, j⟩
  obtain ⟨l, e, t, a, b⟩ := near
  exfalso
  exact cost.not_ge ((f _ h l e t a).trans
    ((dist_triangle _ v.pt _).trans (add_le_add ((dist_comm _ _).trans_le g.dist) b)))

lemma exclude [Sky] (s : Ev (Envelope c R C tag x y)) (sep : Ev (Run.Sep c.d x.t y.t))
    (h : Ev (¬ w.Core x)) (b : Ev (w.Box y)) :
    Ev (w.Box x) := by
  have n := w.net_box b
  have g := p.no_split s (by
    change Ev (v y ∈ Icc _ _ ∧ ‖θ y‖ ≤ _)
    vdom +npow [b.mono (·.2.1), w.shape n, w.cash])
  have m : w.Narrow y := by
    unfold Narrow
    vdom [b.mono (·.2.2.2), angle_le (b.mono (·.2.2.1))]
  have mx : w.Narrow x := w.transfer (p.glide (j := .base) g).near.symm (fun _ => m) id
  have den : Ev (-v x ≤ w.r^35) :=
    p.preserve (j := .base) (p.glide g) sep n (fun _ => m)
      (b.mono fun e => neg_le.mp e.2.1.1)
  have box : Ev (‖P x‖ ≤ w.r^22) := by
    simp only [← facets]
    apply eventually_all.mpr
    intro i
    exact p.preserve (j := .pole i) (p.glide g) sep n (fun _ => m)
      (b.mono fun e => (facets _ _).mpr e.2.2.2 i)
  evt [p.back s sep n, p.front s sep h n, den, w.signed mx, box] with ew f d signed box
  exact ⟨ew, ⟨neg_le.mp d, by linarith only [f, show 0 ≤ w.r^90 by positivity]⟩, signed, box⟩

lemma enters [Sky] (s : Ev (Envelope c R C tag x y)) (sep : Ev (Run.Sep c.d x.t y.t))
    (h : Ev (¬ w.Core x)) (b : Ev (w.Core y)) :
    Ev (Gate w.r y ∨ w.Box y) := by
  have ok := s.mono Envelope.right
  have n := w.net_core b
  have shift : ordinary.Dom (dist x.pt y.pt) (w.r^100) := by
    vdom [s.mono Envelope.disp, c.eventual, p.short]
  have hi : Ev (v y ≤ -(w.r^90)/2) := by
    vdom +npow [p.front s sep h n, (pos_move shift).1, w.cash]
  by_cases d : Ev (w.r^24 ≤ dist y.dir (axisDir y.pt))
  · have u : Ev (‖θ y‖ ≤ w.r^14) := by vdom [w.shape n]
    evt [b, hi, d, u]
    exact .inl ⟨⟨b.2, hi⟩, u, d⟩
  · have t : Thin y := by
      unfold Thin
      vdom +npow [d, axis ok, w.cash]
    have box : Ev (‖P y‖ ≤ w.r^22) := by
      vdom +npow [d, axis ok, ratio_le t, w.cash]
    unfold Net at n
    evt [n, hi, neg t, box] with n hi t box
    exact .inr ⟨n.2, ⟨n.1, hi⟩, t, box⟩

/-- Uniform one-step assertion. Can run internal induction
for exclusion from Box and for the gate property. -/
lemma step [Sky] (C : ℝ) : Ev (∀ b x y, Envelope c R C b x y → Run.Sep c.d x.t y.t →
    ¬ w.Core x → ¬ w.Box x →
    ¬ w.Box y ∧ (w.Core y → Gate w.r y)) := by
  refine Ev.forall_iff.mpr fun b => Ev.forall_iff.mpr fun x =>
    Ev.forall_imp.mpr fun y s => Ev.imp_iff.mpr fun dt =>
    Ev.imp_iff.mpr fun hx => Ev.imp_iff.mpr fun nx => ?_
  have ny : Ev (¬ w.Box y) :=
    Ev.not_iff.mpr fun ny => Ev.not_iff.mp nx (p.exclude s dt hx ny)
  refine Ev.and_iff.mpr ⟨ny, Ev.imp_iff.mpr fun a => ?_⟩
  evt [ny, p.enters s dt hx a] with ny u
  exact u.resolve_right ny

end Pace
end Caliber
end Guard

/-!
## Route selection and reporting

Choose gate scale and exclusion geometry, a safety margin, then use
Transit to freeze an angular incidence threshold; take step width last.
Can stop on leaving a tiny neighborhood of the target wedge. Otherwise
each non-core step starts and finishes safely by wedge geometry. Set a
long enough step-count cutoff (through a multiple of log K): this is
not actually reached since Transit gives either redshift (so low
frequency after a controlled time) or held propagation. The latter
has entry and peel poses; its endpoint is not near the gate.
-/

open Guard
open Scan (Node)
open Drop (Gate)

namespace Pilot

variable [Epoch]

/-- Choices for the routing problem: launch clearance `δ`, frequency
ceiling exponent `x` and spill count ceiling `n`. See `routing`. -/
structure Plan where
  x : ℝ
  n : ℕ
  δ : ℋ ℝ
  w : Caliber
  w_margin : Margin w.r
  start (y : ℋ (X 4)) : Center δ y → Ev (w.r ≤ ‖pos y‖)
  c : Clock
  good : c.Good R
  ready : Transit.Ready R c n
  safe : Ev (∀ y ∈ Ep.wedge 25, w.r^100 ≤ ‖pos y‖ → R.safeAt (2*c.δ) y)
  peel : Ep.Bias.Peeling c.δ
  shrink : Ev (4*c.δ ≤ δ)
  width : Ev (c.δ ≤ w.r)
  C : ℝ
  cp : 1 ≤ C
  envelope : Ev (∀ b x y, stepReach c R b x y → Run.Sep c.d x.t y.t → Envelope c R C b x y)

namespace Plan
variable (p : Plan)

/-- Total flight time allowance (log K units) with slack over both the
wire and the redshift horizons. -/
def budget := max (2.06*Ep.b) (p.x/Ep.κ) + 1

def steps [Cur] := ⌈2 * p.budget * Real.log K.val / p.c.d⌉₊

def route : Helm where
  c := p.c
  steps := p.steps
  spills := p.n
  r := p.w.r
  accept q := K.val ^ (0.9 * R.base) < q.freq ∧ ¬ p.w.Core q ∧
    ∃ x ∈ Ep.wedge 25, dist x q.pt < p.c.d

lemma bp : 0 < Ep.b := Ep.Bias.b_pos

lemma cost : 0 < p.budget := by
  unfold budget
  exact add_pos (lt_max_of_lt_left (mul_pos (by norm_num) bp)) one_pos

lemma count : Ev ((p.steps : ℝ) ≤ p.c.D.val ^ 2 ∧
    p.budget * Real.log K.val ≤ p.steps * (p.c.d/2) ∧
    p.steps * (3*p.c.d/2) ≤ 6*p.budget * Real.log K.val) := by
  let v : ℋ ℝ := 2*p.budget * Real.log K.val / p.c.d
  have low : Ev (2⁻¹ < v) := by
    unfold v
    dominance only [Scale.large_log K 1, p.cost, p.c.mag, p.c.eventual]
  have high : Ev (2 * v ≤ p.c.D.val^2) := by
    unfold v
    dominance only [p.good.domLog, p.c.mag]
  evt [p.c.eventual, low, high] with d low high
  have h : v ≤ p.steps := Nat.le_ceil v
  have g : (p.steps : ℝ) ≤ 2*v := (Nat.ceil_lt_two_mul low).le
  refine ⟨g.trans high, ?_, ?_⟩
  · linarith only [(div_le_iff₀ d).mp h]
  · unfold v at g
    rw [← mul_div_assoc] at g
    linarith only [(le_div_iff₀ d).mp g]

lemma length : ordinary.Dom (p.steps * (3*p.c.d/2)) (Real.log K.val) := by
  have n : Ev (0 ≤ (p.steps : ℝ)) := Ev.all (by intro; positivity)
  dominance only [p.count.mono (·.2.2), p.c.eventual, n]

lemma pace : p.w.Pace p.c where
  short := by
    unfold Clock.d
    dominance only [p.width, p.good.delta, p.good.scope.margin.pos]
  tiny := by
    refine Ev.and (fuzz.pos.mono le_of_lt) ?_
    dominance only [fuzz.small, p.w_margin.pos, p.w_margin.mag, p.c.eventual, p.good.d_mag]

/-! ### Safety around launches, through steps; distance to the gate -/

lemma center_safe {y : ℋ (X 4)} (h : Center p.δ y) :
    Ev (R.safeAt (2*p.c.δ) y) := by
  have z : Ev (p.w.r^100 ≤ p.w.r) := by vdom +npow [p.w.cash]
  have a := p.start y h
  unfold Center at h
  evt [p.safe, h, z, a] with f h z a
  exact f _ h.1 (z.trans a)

lemma center_clear {y : ℋ (X 4)} (h : Center p.δ y) :
    Ev (Away R.rulings (4*p.c.δ) y) := by
  unfold Center at h
  evt [p.shrink, h] with u h
  intro l k t g
  exact u.trans (h.2 _ (.inr ⟨l, k, t, g, rfl⟩))

/-- Neighborhood containing Core, Box, and Gate. -/
def Port [Cur] (u : Node) := ‖pos u.pt‖ ≤ p.w.r^3

lemma port : Ev (∀ u, p.w.Core u ∨ p.w.Box u ∨ Gate p.w.r u → p.Port u) := by
  refine Ev.forall_imp.mpr fun u h => ?_
  unfold Port
  have e := pos_norm u
  by_cases n : p.w.Net u
  · have z := p.w.shape n
    unfold Caliber.Net at n
    vdom +npow [n.mono And.left, z, e, p.w.cash]
  simp only [Ev.or_iff] at h
  rcases h with h | h | h
  · exact (n (p.w.net_core h)).elim
  · exact (n (p.w.net_box h)).elim
  · change Ev (v u ∈ Set.Icc _ _ ∧ ‖θ u‖ ≤ _ ∧ _) at h
    vdom +npow [h, e, p.w.cash]

lemma tip {u : ℋ Node} (h : ordinary.Dom (pos u.pt) (p.w.r^100)) :
    Ev (p.w.Core u) := by
  unfold Caliber.Core Caliber.Wall
  vdom +npow [pos_norm u, h, p.w.cash]

/-- Safety through any continued step. Starting outside the core
gives clearance even at a nearby wedge point. -/
lemma after [Sky] : Ev (∀ u v : Node, p.route.accept u → dist u.pt v.pt ≤ p.C * p.c.d →
    R.safeAt p.c.δ v.pt) := by
  refine Ev.forall_iff.mpr fun u => Ev.forall_imp.mpr fun v h => Ev.imp_iff.mpr fun step => ?_
  obtain ⟨x, j⟩ := Ev.exists_iff.mp (h.mono (·.2.2))
  have du : Ev (dist x u.pt < p.c.d) := j.mono And.right
  have lo : Ev (p.w.r^100 ≤ ‖pos x‖) := by
    by_contra z
    exact Ev.not_iff.mp (h.mono (·.2.1)) (p.tip (by
      vdom [pos_lip x u.pt, z, p.pace.short, du]))
  have mv : Ev (p.c.δ + dist v.pt x ≤ 2*p.c.δ) := by
    vdom [p.c.eventual, p.c.mag, p.good.delta, p.good.scope.margin.pos, step, du]
  evt [p.safe, mv, j, lo] with f mv j lo
  exact Region.safeAt.shift (f _ j.1 lo) mv

lemma quick [Sky] {y : ℋ (X 4)} (h : Center p.δ y) :
    Ev (∀ (u : Node) t, dist y u.pt ≤ √p.c.d + 2*p.C*t → p.Port u → p.w.r^5 ≤ t) := by
  refine Ev.forall_iff.mpr fun u => Ev.forall_imp.mpr fun t g => Ev.imp_iff.mpr fun b => ?_
  unfold Port at b
  by_contra z
  have low : Ev (dist y u.pt ≤ √p.c.d + 2*p.C*p.w.r^5) := by
    evt [g, Ev.not_iff.mpr z] with g z
    apply g.trans
    gcongr
    · price only [p.cp]
    exact le_of_not_ge z
  have s : ordinary.Dom (dist y u.pt) (p.w.r^5) := by
    dominance only [p.c.eventual, p.pace.short, p.w.small, low,
      Ev.all (dist_nonneg (x := y) (y := u.pt))]
  vdom +npow [s, pos_lip y u.pt, b, p.start y h, p.w.cash]

variable {k : Shape} {a : ℋ (Atom R k)}

abbrev trace [Cur] (a : Atom R k) :=
  (p.route.input a).Reaches p.c.d p.route.reach

lemma tiny : Ev (√p.c.d ≤ p.c.δ) := by
  simpa only [one_mul] using p.good.spare_sqrt 1

/-- Through the whole propagation, safety for ERun, and only reach the
core at the detachment gate. Can't reach any gate too quickly. -/
lemma checkpoint [Sky] (s : p.route.Seed p.δ p.x a) :
    Ev (∀ q, p.trace a q →
      R.safeAt p.c.δ q.node.pt ∧
      (p.w.Core q.node → Gate p.w.r q.node) ∧
      (Gate p.w.r q.node → p.w.r^5 ≤ q.node.t - a.s)) := by
  obtain ⟨y, h, close⟩ := s.1
  evt [p.port, p.quick h, p.center_safe h, p.tiny, close, p.after, p.envelope,
    p.pace.step p.C, p.w.positive] with port quick safe tiny near after env gate r
  change dist a.node.pt y ≤ √p.c.d at near
  rw [dist_comm] at near
  have move (q) (h : p.trace a q) :
      R.safeAt p.c.δ q.node.pt ∧ ¬ p.w.Box q.node ∧
      (p.w.Core q.node → Gate p.w.r q.node) ∧
      dist y q.node.pt ≤ √p.c.d + 2*p.C*(q.node.t - a.s) := by
    apply Run.Input.Reaches.induction h
    · change R.safeAt p.c.δ a.node.pt ∧ ¬ p.w.Box a.node ∧
        (p.w.Core a.node → _) ∧ dist y a.node.pt ≤ _ + _ * (a.s - _)
      simp only [sub_self, mul_zero, add_zero]
      have n : ¬ p.Port a.node := fun h =>
        (pow_pos r 5).not_ge (quick _ 0 (by simpa using near) h)
      exact ⟨Region.safeAt.shift safe (by vprice only [tiny, near]),
        fun b => n (port _ (.inr (.inl b))), fun b => (n (port _ (.inl b))).elim, near⟩
    · rintro u v _ s ⟨_, no, _, d⟩
      obtain ⟨b, g, -⟩ := s.move
      have e := env _ _ _ g s.sep
      have h := s.can.2.2
      have a := gate _ _ _ e s.sep h.2.1 no
      refine ⟨after _ _ h e.disp, a.1, a.2, (dist_triangle _ u.node.pt _).trans ?_⟩
      have z := mul_le_mul_of_nonneg_left s.sep.1 (zero_le_one.trans p.cp)
      linarith only [d, e.disp, z]
  intro q hq
  obtain ⟨f, -, k, d⟩ := move _ hq
  exact ⟨f, k, fun g => quick _ _ d (port _ (.inr (.inr g)))⟩

lemma initial (s : p.route.Seed p.δ p.x a) :
    Ev (Away R.rulings p.c.δ a.pt ∧ a.node.ok ∧ Away R.rulings (p.c.d^8) a.pt) := by
  obtain ⟨y, h, g⟩ := s.1
  have d : Ev (p.c.d^8 ≤ p.c.δ) := by
    unfold Clock.d
    dominance only [p.good.delta, p.good.scope.margin.pos]
  evt [p.tiny, d, g, s.2, p.center_clear h] with tiny d g s f
  change dist a.pt y ≤ √p.c.d at g
  have t : Away R.rulings p.c.δ a.pt := fun l k u h => by vprice only [tiny, g, f _ k _ h]
  exact ⟨t, (Real.rpow_pos_of_pos K.pos _).trans_le s.2.1, fun _ i _ j => d.trans (t _ i _ j)⟩

/-! ### Transit tests and frequency bounds -/

lemma protected_ [Sky] (s : p.route.Seed p.δ p.x a) : Transit.Protected p.c (p.route.input a) :=
  p.ready _ _ ((p.initial s).mono (·.2.1)) ((p.initial s).mono (·.1))
    (p.count.mono And.left) (Ev.all le_rfl)
    ((p.checkpoint s).mono fun f q h => (f q h).1)

variable {q : ℋ Point}

/-- Positive exponent lower bound even at low-frequency stops:
the last step can only lose a subpower ratio. -/
lemma lower [Sky] (s : p.route.Seed p.δ p.x a) (r : Ev (p.trace a q)) :
    K.Lo (R.base/2) q.node.freq := by
  have cases : Ev (q.node.freq = a.M ∨ ∃ u,
      p.trace a u ∧ (p.route.input a).Step p.c.d p.route.reach u q) := by
    evt [r]
    generalize q = q₀ at r ⊢
    apply Input.Reaches.induction r
    · exact .inl rfl
    · exact fun _ _ h s _ => .inr ⟨_, h, s⟩
  rcases Ev.or_iff.mp cases with h | h
  · dominance only [h, s.2.mono (·.2.1), R.base_pos]
  obtain ⟨u, stop⟩ := Ev.exists_iff.mp h
  have f : Ev (K.val^(0.9*R.base) < u.node.freq) := stop.mono (·.2.can.2.2.1)
  dominance only [f, (p.protected_ s).step u q stop, R.base_pos]

lemma elapsed (r : Ev (p.trace a q)) :
    Ev ((q.n = p.steps → p.budget * Real.log K.val ≤ q.node.t - a.s) ∧
      0 ≤ q.node.t - a.s ∧ q.node.t - a.s ≤ p.steps * (3*p.c.d/2)) := by
  evt [p.count, r, p.c.eventual] with count r dp
  obtain ⟨lo, hi⟩ := Input.Reaches.elapsed r
  exact ⟨fun e => count.2.1.trans (e ▸ lo), le_trans (by positivity) lo,
    hi.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Input.Reaches.count r).1) (by positivity))⟩

lemma time (r : Ev (p.trace a q)) : Ev (a.s ≤ q.node.t) ∧ ∃ T, K.Mag T (Real.exp (q.node.t-a.s)) :=
  ⟨(p.elapsed r).mono (fun h => sub_nonneg.mp h.2.1),
    Scale.exists_mag_exp.mpr (by vdom [p.length, (p.elapsed r).mono And.right])⟩

/-- Step-count cutoff isn't reached. We also have the right frequency
bounds: positive exponent and never beyond the ceiling. -/
lemma fares [Sky] (s : p.route.Seed p.δ p.x a) (r : Ev (p.trace a q)) :
    Ev (q.n < p.steps) ∧ K.Lo (R.base/2) q.node.freq ∧ K.Bd p.x q.node.freq := by
  obtain ⟨T, t⟩ := (p.time r).2
  obtain ⟨m, f⟩ := (p.protected_ s).fare _ _ r t
  have ratio : K.Mag m (q.node.freq / a.M) := f.scale
  have start := s.2.mono (·.2.1)
  have cap := s.2.mono (·.2.2)
  have low := p.lower s r

  have data : m ≤ 0 ∧ T+1 ≤ p.budget := by
    unfold budget
    rcases (f.interior rfl).2 with red | ⟨rfl, h⟩
    · -- Can't redshift through the whole allowance and still be at positive exponent.
      have mx : R.base/2 ≤ m+p.x := by dominance only [start, cap, ratio, low]
      refine ⟨by price only [Ep.κ_pos, f.nonneg, red],
        add_le_add_left (le_max_of_le_right ((le_div_iff₀ Ep.κ_pos).mpr ?_)) _⟩
      linarith only [red, mx, R.base_pos]
    · exact ⟨le_rfl, add_le_add_left (le_max_of_le_left h.limit) _⟩

  refine ⟨?_, low, by dominance only [start, cap, ratio, data.1]⟩
  evt [r, p.elapsed r, Scale.mag_exp_iff.mp t (1/2) (by norm_num)] with r e f
  refine lt_of_le_of_ne (Input.Reaches.count r).1 (fun h => ?_)
  have g := Real.log_pos K.one_lt
  linarith only [e.1 h, (abs_le.mp f).2, g, mul_le_mul_of_nonneg_right data.2 g.le]

lemma shadow [Sky] (s : p.route.Seed p.δ p.x a) (r : Ev (p.trace a q)) :
    Ev (q.node.pt ∈ Ep.work 58) := by
  evt [Desk.wedge.ev_punct_subset_work (Ep.levEv 58), p.checkpoint s,
    p.good.scope.margin.pos, r] with g h pos r
  exact g (Region.safeAt.mem (h _ r).1 pos.le)

lemma axis_cost [Sky] (x : ℋ (X 4)) :
    ordinary.Dom (dist x (Ep.station.orbit.ray (x 0))) ‖pos x‖ := by
  let y : ℋ (X 4) := X.cons (x 0) Cyl.focus
  have lip := Desk.wedge.lip_stat (ψ x) y
  have dist_eq : Ev (dist (ψ x) y = ‖pos x‖) := Ev.all (Ep.dist_focus _)
  have eq : Ev (Ep.station.orbit.phi (ψ x) = x) := lens.link.mono (fun l => l.right x)
  evrw [dist_eq, eq] at lip
  exact lip

lemma held [Sky] (s : p.route.Seed p.δ p.x a) (r : Ev (p.trace a q))
    {m T : ℝ} (v : K.Mag m a.M) (nn : 0 ≤ T)
    (h : Transit.Held a.node q.node T) :
    p.route.Holds a.node q.node m m T where
  high := by
    have l : K.Lo (1.0558*Ep.a) a.M := h.high
    dominance only [l, v]
  freq := rfl
  limit := h.limit
  entry := h.entry
  peel t := by
    have u := h.peel 1.025 (by linarith only [bp, t])
    have j := p.peel q.node u (p.shadow s r)
    refine ⟨u, fun x d => (j x ?_).1, ?_⟩
    · change Ev (_ ≤ √p.c.d) at d
      vdom [d, p.tiny]
    · intro x d b
      change Ev (_ ≤ 2 * √p.c.d) at d
      have g : Ev (2 * √p.c.d ≤ p.c.δ ∧ p.c.d ^ (0.2 : ℝ) ≤ p.c.δ) := by
        rw [Ev.and_iff]
        exact ⟨p.good.spare_sqrt _, by
          unfold Clock.d
          dominance only [p.good.delta, p.good.scope.margin.pos]⟩
      evt [(j x (by vdom [d, g])).2 b, g] with f g
      exact fun _ h _ r => g.2.trans (f _ h _ r)
  notGate gate := by
    obtain ⟨sp, -⟩ := Ep.Bias.peel_contact
      (h.peel 3 (by linarith only [nn, bp])) (p.shadow s r)
    have k : Ev (p.Port q.node) := by
      evt [p.port, gate] with f g
      exact f _ (.inr (.inr g))
    unfold Kit.Spacious at sp
    unfold Port at k
    vdom! +npow [sp, axis_cost q.node.pt, k, p.w.cash]

lemma report [Sky] (s : p.route.Seed p.δ p.x a) : p.route.Report p.x a where
  valid := {
    start := s.2.mono And.left
    away := (p.initial s).mono (·.2.2)
    length := p.count.mono And.left
    safe := (p.checkpoint s).mono fun f _ h => (f _ h).1
    gap := (p.protected_ s).gap.mono fun f _ h _ => f _ h
    freq := fun _ r => (p.fares s r).2 }
  exit := by
    refine Ev.forall_imp.mpr fun q r => ?_
    evt [r, (p.fares s r).1, p.checkpoint s] with r n e
    refine ⟨fun stop => ?_, (e q r).2.2⟩
    unfold Helm.End
    simp only [or_iff_not_imp_left]
    intro count lo gate x hx
    exact le_of_not_gt fun little => stop
      ⟨n, lt_of_not_ge count, lt_of_not_ge lo, mt (e q r).2.1 gate, x, hx, little⟩
  time _ r := p.time r
  frequency q m m' T r fm gm t := by
    obtain ⟨f, h⟩ := (p.protected_ s).fare _ _ r t
    have k : K.Mag f (q.node.freq / a.M) := h.scale
    have eq : f = m' - m := by dominance only [fm, gm, k]
    subst f
    refine ⟨h.nonneg, ?_⟩
    rcases (h.interior rfl).2 with h | ⟨e, u⟩
    · exact .inl h
    · have := sub_eq_zero.mp e
      subst m'
      exact .inr (p.held s r fm h.nonneg u)

lemma guides [Sky] : p.route.Guides p.δ p.x where
  good := p.good
  length c := by
    have f : ordinary.Dom (c * (p.steps * (3*p.c.d/2))) (Real.log K.val) :=
      by dominance only [p.length]
    obtain ⟨_, m⟩ := Scale.exists_mag_exp.mpr f
    exact m.1.modt
  safe h := by
    evt [p.center_safe h, p.good.scope.margin.pos] with f o
    exact Region.safeAt.mono f (show p.c.δ ≤ _ by linarith only [o])
  clear h := by
    evt [p.center_clear h, p.tiny, p.good.scope.margin.pos] with f g o
    intro _ l _ t
    exact (show 3*√p.c.d ≤ _ by linarith only [g, o]).trans (f _ l _ t)
  report := fun s => p.report s

end Plan

end Pilot

open Pilot

/-- Can choose geometry and step rules guiding all eligible launches. -/
public theorem routing : Usually Routing := by
  refine Usually.mono (Sky.usually.and (exists_scope.and (Transit.ready.and envelope))) ?_
  rintro _ ⟨_, scoped', transit, env⟩
  intro δ r margin rm x n
  -- Barrier scale: small compared to all launch clearances.
  obtain ⟨a, m, t, e⟩ := Margin.saturate_ev (P := fun a => a ≤ r ∧
      ∀ y : X 4, Ep.avoids Ep.haze δ y → a ≤ ‖pos y‖) (by
    intro a _ h
    refine Ev.and_iff.mpr ⟨by vdom [rm.pos, rm.2, h],
      Ev.forall_imp.mpr fun y u => ?_⟩
    have g := Desk.wedge
    have l : K.Lo 0 (pos y) := (g.off_station _).mp
      ((g.off_iff _ (Ep.levEv 55)).mpr
        ⟨δ, margin.pos, margin.2, u.mono fun f _ h => f _ (.inl h)⟩)
    vdom [h, l])
  let w : Caliber := ⟨a, m.pos, by vdom [cv_zero_iff.mp t]⟩
  have start (y : ℋ (X 4)) (h : Center δ y) : Ev (a ≤ ‖pos y‖) := by
    unfold Center at h
    evt [e, h]
    exact e.2 _ h.2

  -- Choose a safety margin valid outside the core tip.
  obtain ⟨ε, m', peel⟩ := Ep.Bias.peeling_here
  obtain ⟨ν, f, -, h⟩ := Margin.saturate_ev (P := fun ν =>
      ν ≤ ε ∧ 4*ν ≤ δ ∧ ν ≤ a ∧
        ∀ y ∈ Ep.wedge 25, a^100 ≤ ‖pos y‖ → R.safeAt (2*ν) y) (by
    intro ν _ h
    simp only [Ev.and_iff, Ev.forall_iff, Ev.imp_iff]
    refine ⟨by vdom [h, m'.pos, m'.2], by vdom [h, margin.pos, margin.2],
      by vdom [h, m.pos, m.2], ?_⟩
    intro y hy l
    have q : K.Lo 0 (pos y) := by dominance only [l, m.pos, m.2]
    obtain ⟨d, dm, g⟩ := Desk.wedge.margin (Ep.levN 25) (Ep.levN 58) (by norm_num) hy
      ((Desk.wedge.off_station _).mpr q)
    have r : Ev (2*ν ≤ d) := by vdom [h, dm.pos, dm.2]
    evt [r, g]
    exact Region.safeAt.mono g r)

  -- Finish clock, now that we have Transit to set the incidence threshold.
  obtain ⟨S, scope⟩ := scoped' R ν f
  obtain ⟨η, gap, k⟩ := transit R ν S scope n
  obtain ⟨D, good, -⟩ := scope.clock η gap f.inv
  obtain ⟨C, cp, b⟩ := env R

  simp only [Ev.and_iff] at e h
  let p : Plan := ⟨x, n, δ, w, m, start, _, good, k D good, h.2.2.2,
    peel _ h.1, h.2.1, h.2.2.1, C, cp, b _ good⟩
  exact ⟨p.route, p.guides, m, e.1, le_refl _⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path
