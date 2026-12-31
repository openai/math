module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Turn
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Dock
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthScreen
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle

set_option autoImplicit false

/-!
# Identities on stationary horizons

`Still g`: continuously selfsimilar metric, stationary horizons
of high regularity, given simultaneously in cylinder and
punctured coordinates.

Work at either horizon.
* `shape`: horizon's radial profile.
* `wind`: would-be drift (`turn`, defined for *any* section).
* `track_diff`: it is the actual drift, the time derivative of the
  horizon flow. It also solves the null constraint (`null_vel`).

At an equilibrium (`Fixed`):
* `factor`: log frequency factor per unit time equals minus the
  `rateTest` — a local calculation in punctured variables.
* `radial_ne`: at nonzero rate, the null test has nonzero radial derivative.
* spin formula; `skew` relating spin to first derivatives of drift.

These identities let us compute and perturb the marks of interest.
-/
open scoped Accelerate FastAdditive
open Drive Cyl Filter Set Topology

local macro "room" : tactic => `(tactic| (have := Cut.hM; norm_cast <;> omega))
@[expose] public section

variable [Cut]

/-- Stationary infrastructure for evaluating probes. -/
structure Still (g : Met) : Prop extends Nice g, Steady (toPair g) where
  temporal (y : X 4) : y ≠ 0 → Temporal (g y)

namespace Section
open Extensions

/-- Cylinder time direction. -/
abbrev east : X 4 := X.cons 1 0

abbrev roof (g : Met) (s : Side) := rims (toPair g) s

/-- Static height restricted to angles. -/
def shape (g : Met) (s : Side) (n : X 3) := roof g s (X.cons 0 n)

/-- Event in punctured chart. -/
abbrev loc (g : Met) (s : Side) := event s (shape g s)

/-- Section derivative (in either coordinate chart). -/
abbrev span (g : Met) (s : Side) (n : X 3) := spanD s (shape g s) n

/-- Event in cylinder chart. -/
def base (g : Met) (s : Side) (t : ℝ) (n : X 3) :=
  X.cons t ((loc g s n).tail)

/-- Horizon flow. -/
abbrev track (g : Met) (s : Side) :=
  horFlow s (toPair g s) (roof g s)

/-- Normalized phase-space lift in cylinder coordinates. -/
abbrev lift (g : Met) (s : Side) (n : X 3) :=
  horLift s (roof g s) 0 n

/-- Would-be angular drift. -/
abbrev wind (s : Side) (g : Met) := turn s g (shape g s)

variable {g : Met} (h : Still g) (s : Side)
include h
variable {n : X 3}

theorem shape_time (t : ℝ) (n : X 3) : roof g s (X.cons t n) = shape g s n := by
  simpa only [zero_add] using! (h.periodic_h s t).cons 0 n

theorem shape_ang (n : X 3) : shape g s (ang n) = shape g s n :=
  (h.horizon s).radial_ang _ n

theorem shape_range (n : X 3) : shape g s n ∈ Ioo 0.24 0.26 :=
  (h.horizon s).range _ (mem_univ _)

theorem shape_reg (hn : n ≠ 0) : CAt 30 (shape g s) n := by
  have a : CAt 30 (roof g s) (X.cons 0 n) :=
    ((h.horizon s).reg _ (mem_univ _) (by rw [rad_cons]; exact len_pos.mpr hn)).of_le (by room)
  exact ContDiffAt.comp n a (contDiffAt_const.xcons contDiffAt_id)

theorem soundShape (hn : n ≠ 0) : Sound s g (shape g s) n :=
  ⟨hn, (shape_reg h s hn).differentiableAt (by decide),
    ((by norm_num : (0:ℝ) < 0.24).trans (shape_range h s n).1).ne',
    shape_ang h s, h.temporal _ (event_ne_zero _ _ _)⟩

theorem turns (hn : n ≠ 0) : Turns g s (shape g s) n (wind s g n) :=
  (soundShape h s hn).turns

theorem pos_time (t) (n : X 3) :
    horPos (roof g s) t n = (loc g s n).tail := by
  rw [horPos, shape_time h]
  simp [loc, event]

theorem base_range (hn : n ≠ 0) (t) : rad (base g s t n) ∈ Ioo 0.24 0.26 := by
  rw [base, rad_cons, ← pos_time h s t]
  exact (h.horizon s).len_pos_mem (mem_univ _) hn

theorem metric_time (t) (x : X 3) :
    toPair g s (X.cons t x) = toPair g s (X.cons 0 x) := by
  simpa only [zero_add] using (h.periodic s t).cons 0 x

theorem lift_time (t) (n : X 3) : horLift s (roof g s) t n = lift g s n := by
  simpa only [zero_add] using! congrFun ((h.periodic_h s t).lift s 0) n

section Local
omit h [Cut]
/-! ### Section metric -/

private theorem ell_near {x : X 3} (hx : len x < 0.3) : ell s (X.cons 0 x) = 0 := by
  cases s
  · simp [ell]
  rw [ell, r, rad_cons, Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp

private theorem pun_near {y : X 4} (hy : rad y ≤ 0.6) :
    pun s y = Real.exp (s.sign * y 0) • X.cons s.sign y.tail := by
  cases s
  · rw [pun_inner hy, Side.sign, neg_one_mul]
  · rw [pun_outer hy, Side.sign, one_mul]

private theorem jac_pun {x : X 3} (hx : len x < 0.3) (a : ℝ) {v : X 4} (hv : v 0 = 0) :
    (jac (pun s) (X.cons 0 x)).mv (a • east + v) = a • T s (X.cons s.sign x) + v := by
  let p := fun t : ℝ => X.cons 0 x + t • (a • east + v)
  have d : HasDerivAt p (a • east + v) 0 := hasDerivAt_affine ..
  have dt : HasDerivAt (fun t => p t 0) a 0 := by
    simpa [east, hv] using hasDerivAt_pi.mp d 0
  have j := (dt.const_mul s.sign).exp.smul ((hasDerivAt_const _ s.sign).xcons d.xtail)
  rw [jac_mv]
  refine (((pun_cAt s 1 _).differentiableAt (by decide)).along_line _).unique ?_
  refine HasDerivAt.congr_deriv (j.congr_of_eventuallyEq ?_) ?_
  · have r : rad (p 0) < 0.6 := by simpa [p, rad_cons] using hx.trans (by norm_num)
    filter_upwards [(continuous_rad.continuousAt.comp d.continuousAt).eventually (gt_mem_nhds r)]
      with t ht
    exact pun_near s ht.le
  · have e : X.cons 0 v.tail = v := hv ▸ X.cons_tail v
    simp [p, east, T, e, smul_smul, mul_comm, add_comm]

theorem loc_time (n : X 3) : loc g s n 0 = s.sign := by simp [loc, event]
end Local

private theorem pair_bil {x : X 4} (hx : len x.tail < 0.3) (xt : x 0 = s.sign)
    (t a b : ℝ) {v w : X 4} (hv : v 0 = 0) (hw : w 0 = 0) :
    (toPair g s (X.cons t x.tail)).bil (a • east + v) (b • east + w) =
      (g x).bil (a • T s x + v) (b • T s x + w) := by
  have e : X.cons s.sign x.tail = x := xt ▸ X.cons_tail x
  rw [metric_time h, toPair, ell_near s hx, mul_zero, Real.exp_zero, one_smul, pullMetric,
    Mat.pull_bil, jac_pun s hx a hv, jac_pun s hx b hw,
    pun_near s (by rw [rad_cons]; linarith)]
  simp [e]

theorem span_time (hn : n ≠ 0) (v : X 3) : span g s n v 0 = 0 := by
  rw [span, spanD_apply _ hn ((shape_reg h s hn).differentiableAt (by decide)), X.cons_zero]

private theorem near (hn : n ≠ 0) : len (loc g s n).tail < 0.3 := by
  have e := (base_range h s hn 0).2
  rw [base, rad_cons] at e
  linarith

/-- Change of chart at the section: identify east with T and
keep spatial vectors unchanged. -/
theorem base_bil (hn : n ≠ 0) (t a b : ℝ) {v w : X 4} (hv : v 0 = 0) (hw : w 0 = 0) :
    (toPair g s (base g s t n)).bil (a • east + v) (b • east + w) =
      (g (loc g s n)).bil (a • T s (loc g s n) + v) (b • T s (loc g s n) + w) := by
  exact pair_bil h s (near h s hn) (loc_time s _) t a b hv hw

theorem span_bil (hn : n ≠ 0) (t : ℝ) (v w : X 3) :
    (toPair g s (base g s t n)).bil (span g s n v) (span g s n w) =
      (g (loc g s n)).bil (span g s n v) (span g s n w) := by
  simpa using base_bil h s hn t 0 0 (span_time h s hn v) (span_time h s hn w)

/-!
### Generator velocity on the section

Follow a generator. Its velocity in cylinder coordinates is
east plus section derivative applied to angular velocity. Use that the
generator is a ray lifting to the section normal in phase space (`taut`):

* Velocity pairs against spatial vectors by this normal times the
  affine tick (`normal_eq`).
* Hence orthogonality, identifying angular velocity with the wind.
-/

theorem base_reg (hn : n ≠ 0) (t : ℝ) : CAt 30 (base g s t) n := by
  exact contDiffAt_const.xcons (event_reg s hn (shape_reg h s hn)).xtail

theorem base_deriv (hn : n ≠ 0) (t : ℝ) : HasFDerivAt (base g s t) (span g s n) n := by
  have e : base g s t = fun y => loc g s y + X.cons (t-s.sign) 0 := by
    funext y
    exact X.ext_tail (by simp [base, loc_time]) (by simp [base])
  rw [e]
  exact ((soundShape h s hn).diff.hasFDerivAt).add_const _

theorem base_ang (t : ℝ) (n : X 3) :
    base g s t (ang n) = base g s t n := by
  simp [base, loc, event, shape_ang h]

theorem hor : IsHorizon 2 s (toPair g s) univ (roof g s) :=
  (h.horizon s).of_le (by room)

theorem good : GoodSide 2 s (toPair g s) :=
  (h.good.of_le (by room)).side _

theorem track_mem (hn : n ≠ 0) (t u : ℝ) : track g s t u n ∈ shell 3 :=
  (hor h s).flow_mem (good h s) t u hn

theorem track_self (hn : n ≠ 0) (t : ℝ) : track g s t t n = ang n :=
  (hor h s).flow_self (mem_univ _) hn

theorem track_trans (hn : n ≠ 0) (t u v : ℝ) :
    track g s u v (track g s t u n) = track g s t v n :=
  (hor h s).flow_trans (good h s) t u v hn

theorem flows (hn : n ≠ 0) (t u : ℝ) :
    Ray.Flows (toPair g s) 0 t u (lift g s n) := by
  rw [← lift_time h s t]
  exact ((hor h s).segment_lift (good h s) t u hn).flows

theorem freq (hn : n ≠ 0) : Ray.freq (lift g s n) = 1 :=
  (hor h s).freq_lift (by decide) (mem_univ _) hn

theorem dflow (hn : n ≠ 0) (t u : ℝ) :
    Ray.dflow (toPair g s) t u (lift g s n) = lift g s (track g s t u n) := by
  rw [← lift_time h s t, (hor h s).dflow_lift (good h s) _ _ hn, lift_time h]

theorem lift_ang (n : X 3) : lift g s (ang n) = lift g s n :=
  (hor h s).lift_ang 0 n

theorem lift_event (t) (n : X 3) : Ray.event t (lift g s n) = base g s t n := by
  unfold lift Ray.event horLift base
  rw [pos_time h]

theorem taut (hn : n ≠ 0) (v : X 3) :
    (lift g s n).2 ⬝ᵥ (span g s n v).tail = 0 := by
  have r : DifferentiableAt ℝ (lift g s) n :=
    (((hor h s).reg_lift (by decide : 1+1 ≤ (2:ℕ∞)) (mem_univ 0) hn).differentiableAt
      (by decide)).comp n ((differentiableAt_const _).prodMk differentiableAt_id)
  have d := (base_deriv h s hn 0).fderiv
  rw [show base g s 0 = fun z => X.cons 0 (lift g s z).1 from
    (funext (lift_event h s 0)).symm] at d
  rw [← d, X.fderiv_cons (differentiableAt_const _) r.fst, X.tail_cons,
    fderiv.fst r]
  exact (hor h s).taut_lift le_rfl (mem_univ _) hn v

theorem rayGood (hn : n ≠ 0) (t) : Ray.Good (toPair g s) 0 t (lift g s n) := by
  have d := (flows h s hn t t).good
  rwa [Ray.flow_self] at d

open Ray (velocity tick)

private theorem vel (hn : n ≠ 0) {t : ℝ} {w : X 3}
    (hw : HasDerivAt (fun u => len n • track g s t u n) w t) :
    east + span g s n w =
      tick (toPair g s) 0 t (lift g s n) • velocity (toPair g s) 0 t (lift g s n) := by
  have ray := (flows h s hn t t).deriv_dflow
  rw [dflow h s hn, track_self h s hn, lift_ang h] at ray
  have d := (hasDerivAt_id' t).xcons ray.fst_val
  simp only [Ray.drhs, Prod.fst_sub, Prod.smul_fst, smul_zero, sub_zero] at d
  rw [← (rayGood h s hn t).base]
  have b := (base_deriv h s hn 0).comp_hasDerivAt_of_eq t hw
    (by rw [track_self h s hn, len_smul_ang])
  have a := ((hasDerivAt_id' t).xcons (hasDerivAt_const _ (0 : X 3))).add b
  refine a.unique (d.congr_of_eventuallyEq (.of_forall fun u => ?_))
  change X.cons u 0 + base g s 0 _ = Ray.event u _
  rw [dflow h s hn, lift_event h, ← base_ang h, ang_smul (len_pos.mpr hn), base_ang h]
  simp [base, ← X.cons_add]

/-- Pair generator tangent against spatial vectors. -/
private theorem normal_eq (hn : n ≠ 0) {t : ℝ} {w : X 3}
    (hw : HasDerivAt (fun u => len n • track g s t u n) w t)
    {v : X 4} (hv : v 0 = 0) :
    (g (loc g s n)).bil (T s (loc g s n) + span g s n w) v =
      tick (toPair g s) 0 t (lift g s n) * ((lift g s n).2 ⬝ᵥ v.tail) := by
  have e := base_bil h s hn t 0 1 hv (span_time h s hn w)
  rw [zero_smul, zero_add, zero_smul, zero_add, one_smul, one_smul] at e
  rw [(h.symm _).bil, ← e, vel h s hn hw, Mat.bil_smul_right, Mat.bil_eq_dot, ← lift_event h,
    (rayGood h s hn t).mv_velocity, dotProduct_comm, X.dot_tail]
  simp [hv, Ray.momentum, Ray.cov]

private theorem self_deriv (hn : n ≠ 0) (t : ℝ) :
    HasDerivAt (fun u => len n • track g s t u n) (wind s g n) t := by
  have a := ((hor h s).reg_flow (good h s) t t hn).differentiableAt (by decide)
  have d : DifferentiableAt ℝ (fun y => track g s t y n) t :=
    a.comp (f := fun y => (t, y, n)) t ((differentiableAt_const _).prodMk
      (differentiableAt_id.prodMk (differentiableAt_const _)))
  have hd := d.hasDerivAt.const_smul (len n)
  refine hd.congr_deriv ((soundShape h s hn).unique ⟨?_, ?_⟩).symm
  · rw [dotProduct_smul, ← track_self h s hn t]
    exact smul_eq_zero_of_right _ (shell_fderiv_tan d (.of_forall (track_mem h s hn t)) 1)
  · intro v
    exact (normal_eq h s hn hd (span_time h s hn v)).trans (by rw [taut h s hn, mul_zero])

theorem track_diff (t : ℝ) (hn : n ≠ 0) (u : ℝ) :
    HasDerivAt (fun v => track g s t v n) (wind s g (track g s t u n)) u := by
  have mem := track_mem h s hn t u
  have hh := self_deriv h s (ne_zero_of_mem_shell mem) u
  simpa only [len_of_mem_shell mem, one_smul, track_trans h s hn] using hh

/-- Generator null and orthogonal. Allow arbitrary spatial tilt
in the second slot (for the secant equation). -/
theorem null_vel (hn : n ≠ 0) (v : X 3) :
    (g (loc g s n)).bil (T s (loc g s n) + span g s n (wind s g n))
      (T s (loc g s n) + span g s n v) = 0 := by
  have z := span_time h s hn (wind s g n)
  have e := base_bil h s hn 0 1 1 z z
  rw [one_smul, one_smul] at e
  rw [vel h s hn (self_deriv h s hn 0), ← lift_event h,
    Mat.bil_smul_left, Mat.bil_smul_right, (rayGood h s hn 0).bil_velocity,
    Pi.zero_apply, neg_zero, smul_zero, smul_zero] at e
  simpa only [Mat.bil_add_right, (turns h s hn).orth] using e.symm

/-! ## Equilibrium generators -/

/-- Fixed angle. Use all nonzero inputs; no need to be normalized. -/
def Fixed (g : Met) (s : Side) (n : X 3) : Prop :=
  ∀ t u, track g s t u n = ang n

theorem wind_fixed (hn : n ≠ 0) (f : Fixed g s n) :
    wind s g n = 0 := by
  have d := self_deriv h s hn 0
  unfold Fixed at f
  simp only [f, len_smul_ang] at d
  exact d.unique (hasDerivAt_const _ _)

theorem null_fixed (hn : n ≠ 0) (f : Fixed g s n) :
    scaleNorm s g (loc g s n) = 0 := by
  have e := null_vel h s hn 0
  rw [wind_fixed h s hn f, map_zero, add_zero] at e
  exact e

theorem dflow_fixed (hn : n ≠ 0) (f : Fixed g s n) (t u : ℝ) :
    Ray.dflow (toPair g s) t u (lift g s n) = lift g s n := by
  rw [dflow h s hn, f t u, lift_ang h]

private theorem rhs_fixed (hn : n ≠ 0) (f : Fixed g s n) (t : ℝ) :
    Ray.rhs (toPair g s) 0 t (lift g s n) =
      Ray.rate (toPair g s) t (lift g s n) • ((0, (lift g s n).2) : Ray.Phase 3) := by
  have a := (flows h s hn t t).deriv_dflow
  simp only [dflow_fixed h s hn f] at a
  exact sub_eq_zero.mp (a.unique (hasDerivAt_const _ _))

theorem base_good (hn : n ≠ 0) (t) :
    GoodAt 1 (toPair g s) (base g s t n) :=
  ((h.good.of_le (by room)).side s).good _
    ((base_range h s hn t).2.le.trans (by norm_num))

theorem base_metric (hn : n ≠ 0) (t) :
    MetricAt 1 (toPair g s) (base g s t n) :=
  (base_good h s hn t).metricAt

/-!
### Frequency

At a fixed angle we compare the derivative of g(T,T) in slice directions v:

* cylinder chart, using momentum ODE:
  `2 λ g(T,v)` where λ = ray log frequency growth rate.
* punctured chart, on v equal to the metric dual of dt modulo T (so `g(T,v)=1`):
  `-2 (Γ(T,T)⁰ - sign)`.

Hence λ equals minus the rate test; moreover if λ≠0 we detect
a simple radial root.
-/

section Punctured
omit h [Cut]
variable {x : X 4}

private theorem compatible (h : MetricAt 1 g x) (v p q : X 4) :
    (fderiv ℝ g x v).bil p q =
      (g x).bil ((conn g x v).mv p) q + (g x).bil p ((conn g x v).mv q) := by
  rw [metric_compat h, Mat.add_bil]
  simp only [Mat.bil_eq_dot, Mat.mm_mv]
  rw [Mat.dot_tp_mv, dotProduct_comm]

/-- For a direction of constancy of the metric components. -/
private theorem const_diff (h : MetricAt 1 g x) (v p : X 4)
    (h0 : fderiv ℝ g x p = 0) :
    (fderiv ℝ g x v).bil p p =
      -2 * (g x).bil ((conn g x p).mv p) v := by
  have z := compatible h p p v
  rw [h0, Mat.zero_bil] at z
  rw [compatible h, conn_symm h v p, h.symm.self_of_nhds.bil _ p]
  linarith

private theorem normal_test (m : MetricAt 1 g x) (css : Nice g)
    (time : T s x 0 = 1) (z : (g x).bil (T s x) (T s x) = 0) :
    ∃ v : X 4, v 0 = 0 ∧ (g x).bil (T s x) v = 1 ∧
      fderiv ℝ (scaleNorm s g) x v =
        -2 * ((christ g x 0).bil (T s x) (T s x) - s.sign) := by
  let q := (g x).inv.mv east
  have pair (y : X 4) : (g x).bil y q = y 0 := by
    unfold q
    rw [Mat.bil_eq_dot, Mat.mv_inv_mv m.det, X.dot_tail]
    simp [east]
  let v := q - q 0 • T s x
  have e : (g x).bil (T s x) v = 1 := by simp [v, Mat.bil_sub_right, pair, time, z]
  refine ⟨v, by simp [v, time], e, ?_⟩
  have css0 : fderiv ℝ g x (T s x) = 0 := by
    rw [T, map_smul, radial_zero (fun _ p => css.css _ p x), smul_zero]
  have d : fderiv ℝ g x v = fderiv ℝ g x q := by simp [v, css0]
  have l := ((norm_reg m.reg s).differentiableAt (by decide)).along_line v
  have t : HasDerivAt (fun t : ℝ => T s (x+t • v)) (s.sign • v) 0 :=
    (hasDerivAt_affine x v 0).const_smul s.sign
  rw [l.unique (HasDerivAt.matBil ((m.reg.differentiableAt (by decide)).along_line v) t t),
    zero_smul, add_zero, d, const_diff m _ _ css0, pair, conn_mv]
  rw [Mat.bil_smul_left, Mat.bil_smul_right, (css.symm x).bil v, e]
  simp only [smul_eq_mul]; ring

end Punctured

section Cylinder
omit h [Cut]
open Ray

-- Hamiltonian in slice time: d_x H = -p', also equals -tick/2 times
-- the metric variation on velocity. Use tick • velocity = east.

private theorem pulse {G : Met} {t : ℝ} {z : Ray.Phase 3}
    (g : Ray.Good G 0 t z)
    {r : ℝ} (e : rhs G 0 t z = r • ((0, z.2) : Ray.Phase 3))
    {v : X 4} (hv : v 0 = 0) :
    (fderiv ℝ G (Ray.event t z) v).bil east east =
      2 * r * (tick G 0 t z * (z.2 ⬝ᵥ v.tail)) := by
  have d := (omega_hamil _ _ _).trans (fderiv_right (g.reg_H.differentiableAt (by decide)) (v.tail, 0))
  rw [fderiv_H (g.metric.of_le (by decide)) (g.mass.of_le (by decide)) g.rad] at d
  have j : Ray.event 0 (v.tail, (0 : X 3)) = v := hv ▸ X.cons_tail v
  change omega (v.tail, 0) (rhs G 0 t z) = _ at d
  rw [e, j] at d
  simp only [omega, Ray.taut, zero_dotProduct, Prod.smul_snd, smul_dotProduct, dotProduct_zero,
    Ray.delta, smul_eq_mul, fderiv_zero, Pi.zero_apply, zero_apply] at d
  have head := g.base
  rw [e, Ray.event, Prod.smul_fst, smul_zero] at head
  rw [east, head, Mat.bil_smul_left, Mat.bil_smul_right, smul_eq_mul, smul_eq_mul]
  unfold velocity tick
  linear_combination 2 * Ray.clock (G (Ray.event t z)) 0 z.2 * d
end Cylinder

section Comparison
variable (hn : n ≠ 0) (f : Fixed g s n) (t : ℝ)
include hn f

private theorem pulse_slice {v : X 4} (hv : v 0 = 0) :
    fderiv ℝ (scaleNorm s g) (loc g s n) v =
      2 * Ray.rate (toPair g s) t (lift g s n) *
        (tick (toPair g s) 0 t (lift g s n) * ((lift g s n).2 ⬝ᵥ v.tail)) := by
  rw [← pulse (rayGood h s hn t) (rhs_fixed h s hn f t) hv, lift_event h]
  have a := HasDerivAt.matBil (((base_metric h s hn t).reg.differentiableAt (by decide)).along_line v)
    (hasDerivAt_const _ east) (hasDerivAt_const _ east)
  rw [Mat.bil_zero_left, Mat.bil_zero_right, add_zero, add_zero] at a
  let p := fun u : ℝ => loc g s n + u • v
  have d := ((norm_reg (h.reg _ (event_ne_zero s (shape g s) n)) s).differentiableAt (by decide))
  refine (d.along_line v).unique (a.congr_of_eventuallyEq ?_)
  have np : rad (p 0) < 0.3 := by simpa [p, rad] using near h s hn
  have cp : Continuous (fun u => rad (p u)) := continuous_rad.comp (by unfold p; fun_prop)
  filter_upwards [cp.continuousAt (gt_mem_nhds np)] with u hu
  have e : X.cons t (p u).tail = base g s t n + u • v := X.ext_tail
    (by simp [base, hv]) (by simp [base, p])
  simpa [e] using! (pair_bil h s hu (by simp [p, hv, loc_time]) t 1 1
    (v := 0) (w := 0) rfl rfl).symm

private theorem rate_eq :
    Ray.rate (toPair g s) t (lift g s n) = -rateTest s g (shape g s) n := by
  have time : T s (loc g s n) 0 = 1 := by cases s <;> simp [T, loc_time, Side.sign]
  have ne : loc g s n ≠ 0 := event_ne_zero _ _ _
  have m : MetricAt 1 g (loc g s n) :=
    ⟨(h.reg _ ne).of_le (by decide), Eventually.of_forall h.symm, (h.temporal _ ne).lorentz.det⟩
  obtain ⟨v, v0, one, d⟩ := normal_test s m h.toNice time (null_fixed h s hn f)
  rw [pulse_slice h s hn f t v0, ← normal_eq h s hn (self_deriv h s hn t) v0,
    wind_fixed h s hn f, map_zero, add_zero, one, mul_one] at d
  rw [neg_mul, ← mul_neg, mul_right_inj' (by norm_num : (2:ℝ) ≠ 0)] at d
  exact d

end Comparison

/-- Ray frequency rate = minus the punctured rate test, at equilibrium. -/
theorem factor (hn : n ≠ 0) (f : Fixed g s n) (t u : ℝ) :
    -Real.log (Ray.factor (toPair g s) t u (lift g s n)) =
      rateTest s g (shape g s) n * (u-t) := by
  let k := rateTest s g (shape g s) n
  let y := fun v => Real.log (Ray.factor (toPair g s) t v (lift g s n)) + k * v
  have dy (v) : HasDerivAt y 0 v := by
    have d := (flows h s hn t v).deriv_logFactor
    rw [dflow_fixed h s hn f, rate_eq h s hn f] at d
    simpa only [mul_one, ← show k = rateTest s g (shape g s) n from rfl, neg_add_cancel]
      using! d.add ((hasDerivAt_id' v).const_mul k)
  have e := is_const_of_deriv_eq_zero (fun v => (dy v).differentiableAt)
    (fun v => (dy v).deriv) t u
  unfold y k at e
  rw [Ray.factor_self (rayGood h s hn t).snd_ne, Real.log_one] at e
  linarith

/-- A simple root for the null test as a function of radius. -/
theorem radial_ne (hn : n ≠ 0) (f : Fixed g s n)
    (hk : rateTest s g (shape g s) n ≠ 0) :
    fderiv ℝ (scaleNorm s g) (loc g s n) (X.cons 0 (ang n)) ≠ 0 := by
  rw [pulse_slice h s hn f 0 (by simp), rate_eq h s hn f]
  refine mul_ne_zero (mul_ne_zero (by norm_num) (neg_ne_zero.mpr hk)) ?_
  rw [X.tail_cons, ang, dotProduct_smul, smul_eq_mul]
  have a := rayGood h s hn 0
  have z := (hor h s).lift_sign (by decide) (mem_univ 0) hn
  exact mul_ne_zero a.tick_pos.ne' (mul_ne_zero (inv_ne_zero (len_ne_zero.mpr hn))
    (right_ne_zero_of_mul z.ne'))

/-!
## Spin

At a fixed generator:
* spinning is measured just by the connection in the east direction
  (`spin_fixed`);
* on section vectors this is the negative skew part of the wind derivative
  (`skew`).
-/

theorem spin_fixed (hn : n ≠ 0) (f : Fixed g s n) (t : ℝ) :
    let b := base g s t n
    let G := toPair g s
    let p := (lift g s n).2
    let Y := screen p 0
    spin G t (lift g s n) =
      (-(G b).bil (screenZ (G b) p) ((conn G b east).mv Y)) /
        Real.sqrt ((G b).bil Y Y) := by
  dsimp only [spin]
  have z := radial_zero (x := (lift g s n).2) (f := fun q => screen q 0)
    (fun r hr => congrFun (screen_smul hr.ne' _) 0)
  rw [rhs_fixed h s hn f, Prod.smul_snd, map_smul, z, smul_zero, zero_add,
    Prod.smul_fst, smul_zero, lift_event h, ← funext (conn_mv _ _ _ _)]

section Skew

private theorem east_diff (hn : n ≠ 0) (t) :
    fderiv ℝ (toPair g s) (base g s t n) east = 0 := by
  have a := ((base_metric h s hn t).reg.differentiableAt (by decide)).along_line east
  have e : (fun u : ℝ => toPair g s (base g s t n + u • east)) =
      fun _ => toPair g s (base g s t n) := by
    ext1 u
    simpa only [east, ← X.cons_smul, mul_one, smul_zero] using
      h.periodic s u (base g s t n)
  rw [e] at a
  exact a.unique (hasDerivAt_const _ _)

theorem skew_conn (hn : n ≠ 0) (t : ℝ) (v w : X 4) :
    let G := toPair g s
    let b := base g s t n
    (G b).bil ((conn G b east).mv v) w +
      (G b).bil ((conn G b east).mv w) v = 0 := by
  dsimp only
  have d := compatible (base_metric h s hn t) east v w
  rw [east_diff h s hn, Mat.zero_bil,
    (base_metric h s hn t).symm.self_of_nhds.bil v] at d
  exact d.symm

variable (t : ℝ) (hn : n ≠ 0) (db : DifferentiableAt ℝ (wind s g) n) (eq : wind s g n = 0)
include hn db eq

-- Differentiate G(east + D b wind, D b w) = 0 in direction v.

private theorem skew1 (v w : X 3) :
    let G := toPair g s
    let b := base g s t
    let D := span g s n
    let H := fderiv ℝ (fderiv ℝ b) n
    (fderiv ℝ G (b n) (D v)).bil east (D w) +
      (G (b n)).bil (D (fderiv ℝ (wind s g) n v)) (D w) +
      (G (b n)).bil east (H v w) = 0 := by
  intro G b D H
  let p := fun u : ℝ => n + u • v
  have pt : p 0 = n := by simp [p]
  have m := base_metric h s hn t
  have d0 : fderiv ℝ b n = D := (base_deriv h s hn t).fderiv
  have d : HasDerivAt (b ∘ p) (D v) 0 :=
    (base_deriv h s hn t).comp_hasDerivAt_of_eq 0 (hasDerivAt_affine ..) pt.symm
  have dg := (m.reg.differentiableAt (by decide)).along_path d
    (by rw [Function.comp_apply, pt])
  have diff := ((base_reg h s hn t).fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have a : HasDerivAt (fderiv ℝ b ∘ p) (H v) 0 := diff.along_line v
  have db' : HasDerivAt (wind s g ∘ p) (fderiv ℝ (wind s g) n v) 0 := db.along_line v
  have z := HasDerivAt.matBil dg
    ((a.clm_apply db').const_add east) (a.clm_apply (hasDerivAt_const _ w))
  simp only [Function.comp_apply, pt, d0, eq, map_zero, add_zero, zero_add] at z
  refine z.unique ((hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq ?_)
  have cp : ContinuousAt p 0 := by unfold p; fun_prop
  have np : p 0 ≠ 0 := by rwa [pt]
  filter_upwards [cp.eventually_ne np] with u nu
  have du : fderiv ℝ b (p u) = span g s (p u) := (base_deriv h s nu t).fderiv
  rw [du]
  have e := base_bil h s nu t 1 0 (span_time h s nu (wind s g (p u))) (span_time h s nu w)
  rw [one_smul, zero_smul, zero_add, one_smul, zero_smul, zero_add] at e
  exact e.trans ((turns h s nu).orth w)

theorem skew (v w : X 3) :
    let G := toPair g s
    let b := base g s t n
    let D := span g s n
    let N := fderiv ℝ (wind s g) n
    2 * (G b).bil ((conn G b east).mv (D v)) (D w) =
      (G b).bil (D (N w)) (D v) - (G b).bil (D (N v)) (D w) := by
  have m := base_metric h s hn t
  have sym := ((base_reg h s hn t).isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField, WithTop.coe_ofNat]; decide)) v w
  have a := skew1 h s t hn db eq v w
  have b := skew1 h s t hn db eq w v
  dsimp only at a b ⊢
  rw [compatible m, sym, conn_symm m _ east, conn_symm m (span g s n v)] at a
  rw [compatible m, conn_symm m _ east] at b
  have e := skew_conn h s hn t (span g s n v) (span g s n w)
  dsimp only at e
  linear_combination a - b + e
end Skew

end Section
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle
