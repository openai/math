module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Lift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFTC -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PathEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEVariableIntegral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Coord.GeoGeodesicCoordNull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

-- internal

/-!
# Ray reduction and geodesic clock

Bridge between full geodesic/Hamilton evolution in one spacetime chart (`Coord`) and
reduced ray evolution. In a temporal chart, slicing full trajectories by time corresponds
to solving the mass shell condition for the temporal momentum. The shell identity
underlies the differential formula for `H` (`fderiv_H`); at constant mass-squared `μ`,
this indeed gives the other components of Hamilton's equations. And the evolution law
for the eliminated component is still true (the Hamilton field kills its Hamiltonian in
the phase variables). In fact for the intrinsically formulated full momentum evolution
(`AlongAt.coAt`) we cover variable `μ`, paying the extra source −(1/2)dμ.

The local bridge is at the level of first derivatives along paths, good for path
comparisons on closed regions. For clarity we speak of "derivatives" even within
a singleton, where we mean assignments fulfilling `HasDerivWithinAt` (not unique).
The bridge along whole trajectories keeps track of conversion between slice time
and affine parameter (`Flows.geodesic` and `flow_of_geodesic`).

Finally we derive covariance under spacetime chart changes by going through
the full equations (null case, `extMap_rhs`; see `Chart` instead for transformations
preserving the foliation by slices).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Extensions
open scoped Est

open _root_.Function Set _root_.Filter Topology

variable {n : ℕ} {G : X (n+1) → Mat (n+1)} {μ : X (n+1) → ℝ}
variable {s t u : ℝ} {z : Phase n}

/-! ## Reduced flow, arbitrary parametrization -/

/-- The reduced equations at a parameter value, allowing slice time
to itself depend on the parameter. -/
structure AlongAt (G : X (n+1) → Mat (n+1)) (μ : X (n+1) → ℝ)
    (T : ℝ → ℝ) (y : ℝ → Phase n) (d : ℝ) (I : Set ℝ) (s : ℝ) : Prop where
  good : Good G μ (T s) (y s)
  time : HasDerivWithinAt T d I s
  phase : HasDerivWithinAt y (d • rhs G μ (T s) (y s)) I s

variable {T : ℝ → ℝ} {y : ℝ → Phase n} {d : ℝ} {I : Set ℝ}

lemma Sol.along (h : Sol G μ y I) (hs : s ∈ I) :
    AlongAt G μ id y 1 I s := /-impl-/
  ⟨h.good _ hs, hasDerivWithinAt_id .., by simpa using h.deriv s hs⟩

lemma Flows.along (h : Flows G μ s t z) :
    AlongAt G μ id (fun u => flow G μ s u z) 1 I t := /-impl-/
  ⟨h.good, hasDerivWithinAt_id .., by rw [one_smul]; exact h.hasDerivAt.hasDerivWithinAt⟩

lemma propagate (hI : OrdConnected I) (hs : s ∈ I) (ht : t ∈ I)
    {P : ℝ → Prop} (h : P s) (k : ∀ u ∈ I, ∀ᶠ v in 𝓝[I] u, P u ↔ P v) : P t := /-impl-/ by
  exact (hI.convex.isPreconnected.induction₂ (fun u v => P u ↔ P v) k
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hs ht).mp h

-- begin internal

open scoped PathEst

private lemma AlongAt.pair (h : AlongAt G μ T y d I s) :
    HasDerivWithinAt (fun u => (T u, y u)) (d, d • rhs G μ (T s) (y s)) I s :=
  h.time.prodMk h.phase

private lemma AlongAt.deriv_label (h : AlongAt G μ T y d I s) (f : Flows G μ (T s) t (y s)) :
    HasDerivWithinAt (fun v => flow G μ (T v) t (y v)) 0 I s := by
  have e : HasDerivWithinAt (fun v => (T v, t, y v)) (d, 0, d • rhs G μ (T s) (y s)) I s := by
    est [h.time, h.phase]
  have k := PathEst.within_moves e (Moves.of_diff f.reg.diff1)
  simpa [f.fderiv_all] using k

-- end internal

/-- No monotonicity of the slice time path needed: nearby, flow back to a fixed time to see
constancy of the label, then use composition and connectedness. -/
lemma flow_along_ord (hI : OrdConnected I) (hs : s ∈ I) (ht : t ∈ I)
    (h : ∀ u ∈ I, ∃ d, AlongAt G μ T y d I u) :
    Flows G μ (T s) (T t) (y s) ∧ flow G μ (T s) (T t) (y s) = y t := /-impl-/ by
  let R u v := Flows G μ (T u) (T v) (y u) ∧ flow G μ (T u) (T v) (y u) = y v
  have tr {u v w} (r : R u v) (q : R v w) : R u w := by
    have f := r.2.symm ▸ q.1
    exact ⟨r.1.trans f, by rw [← r.1.flow_trans f, r.2, q.2]⟩
  refine hI.convex.isPreconnected.induction₂' R ?_ (fun _ _ _ _ _ _ => tr) hs ht
  intro u hu
  obtain ⟨_, a⟩ := h u hu
  have k : ∀ᶠ v in 𝓝[I] u, Flows G μ (T v) (T u) (y v) :=
    (a.time.continuousWithinAt.prodMk
      (continuousWithinAt_const.prodMk a.phase.continuousWithinAt)).eventually
        a.good.flows.eventually
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhdsWithin_iff.mp k
  filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds u hr)] with v hv
  rw [inter_comm] at hv
  have f : Flows G μ (T v) (T u) (y v) := sub hv
  have e : flow G μ (T v) (T u) (y v) = y u :=
    (PathInt.const (fun w => flow G μ (T w) (T u) (y w))
      ((convex_ball u r).ordConnected.inter hI) ⟨Metric.mem_ball_self hr, hu⟩ hv
      (fun w hw => ((h w hw.2).choose_spec.deriv_label (sub hw)).mono inter_subset_right)).trans
      flow_self
  exact ⟨⟨by rw [← e]; exact f.symm, by rw [← e, f.flow_symm]⟩, ⟨f, e⟩⟩

lemma flow_along (h : ∀ u ∈ uIcc s t, ∃ d, AlongAt G μ T y d (uIcc s t) u) :
    Flows G μ (T s) (T t) (y s) ∧ flow G μ (T s) (T t) (y s) = y t := /-impl-/
  flow_along_ord ordConnected_uIcc left_mem_uIcc right_mem_uIcc h

lemma segment_along {D : Set (X (n+1))}
    (h : ∀ u ∈ uIcc s t, ∃ d, AlongAt G 0 T y d (uIcc s t) u)
    (hD : ∀ u ∈ uIcc s t, event (T u) (y u) ∈ D) :
    Segment G (T s) (T t) (y s) D := /-impl-/ by
  refine ⟨(flow_along h).1, fun v hv => ?_⟩
  have c : ContinuousOn T (uIcc s t) := fun u hu => (h u hu).choose_spec.time.continuousWithinAt
  obtain ⟨u, hu, rfl⟩ := intermediate_value_uIcc c hv
  rw [(flow_along_ord ordConnected_uIcc left_mem_uIcc hu h).2]
  exact hD u hu

/-! ## Lifting to the full equations -/

lemma AlongAt.base (h : AlongAt G μ T y d I s) :
    HasDerivWithinAt (fun u => event (T u) (y u))
      ((d * tick G μ (T s) (y s)) • velocity G μ (T s) (y s)) I s := /-impl-/ by
  rw [mul_smul, ← h.good.base]
  unfold event
  est [h.time, h.phase]
  simp only [← X.cons_smul, mul_one, Prod.smul_fst]

-- begin internal

open Mat Coord

-- ∂_x-source in full momentum evolution (before converting to covariant derivative).

private def src (G : X (n+1) → Mat (n+1)) (μ : X (n+1) → ℝ) (t : ℝ) (z : Phase n) : X (n+1) :=
  fun i => -delta (G (event t z)) (μ (event t z)) z.2 (pd i G (event t z)) (pd i μ (event t z))

private lemma src_tail (h : Good G μ t z) : X.tail (src G μ t z) = (rhs G μ t z).2 := by
  rw [h.rhs_eq]
  rfl

private lemma src_zero (h : Good G μ t z) :
    src G μ t z 0 = - fderiv ℝ (uncurry (H G μ)) (t, z) (1, rhs G μ t z) := by
  have e := fderiv_right (h.reg_H.diff (by decide)) (rhs G μ t z)
  change fderiv ℝ (H G μ t) z _ = _ at e
  rw [show (1, rhs G μ t z) = ((1 : ℝ), 0) + (0, rhs G μ t z) by simp [Prod.mk_add_mk], map_add,
    ← e, ← omega_hamil, show omega (rhs G μ t z) (hamil ..) = 0 by simp [rhs, omega], add_zero,
    fderiv_H (h.metric.of_le (by decide)) (h.mass.lower (by decide)) h.rad]
  have p : event 1 (0 : Phase n) = axis (X (n+1)) 0 := X.cons_one_zero
  rw [p, Prod.snd_zero, dotProduct_zero, add_zero]
  rfl

private lemma src_eq (h : Good G μ t z) (d : ℝ) :
    d • src G μ t z =
      (-(d * tick G μ t z / 2)) • (fun i => pd i μ (event t z)) +
      (d * tick G μ t z) • (fullRhs G (event t z, momentum G μ t z)).2 := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fullRhs_snd h.metricAt_one, src, delta,
    momentum, tick, vel]
  ring

-- end internal

lemma AlongAt.coAt (h : AlongAt G μ T y d I s) :
    let a := d * tick G μ (T s) (y s)
    Coord.CoAt G (event (T s) (y s)) (a • velocity G μ (T s) (y s))
      (fun u => momentum G μ (T u) (y u))
      (-(a/2) • (fun i => pd i μ (event (T s) (y s)))) I s := /-impl-/ by
  dsimp only
  unfold CoAt
  rw [conn_smul, tp_smul, smul_mv]
  suffices HasDerivWithinAt (fun u => momentum G μ (T u) (y u)) (d • src G μ (T s) (y s)) I s by
    rw [src_eq h.good] at this
    exact this
  have e := (h.good.reg_H.diff (by decide)).hasFDerivAt.comp_hasDerivWithinAt _ h.pair
  rw [show (d, d • rhs G μ (T s) (y s)) = d • ((1 : ℝ), rhs G μ (T s) (y s)) by simp [Prod.smul_mk],
    map_smul] at e
  simp only [Function.comp_def, uncurry] at e
  change HasDerivWithinAt (fun u => X.cons (- H G μ (T u) (y u)) (y u).2) _ _ _
  est [h.phase]
  rw [← smul_neg, ← src_zero h.good, Prod.smul_snd, ← src_tail h.good,
    smul_eq_mul, X.cons_smul, X.cons_tail]

variable {m : ℝ}

-- begin internal

private lemma pd_const_vec (m : ℝ) (x : X (n+1)) :
    (fun i => pd i (fun _ => m) x) = (0 : X (n+1)) := by
  funext i
  exact pd_const ..

-- end internal

lemma Good.tail_rhs (h : Good G (fun _ => m) t z) :
    let μ := fun _ : X (n+1) => m
    X.tail ((conn G (event t z) (event 1 (rhs G μ t z))).tp.mv (momentum G μ t z)) =
      (rhs G μ t z).2 := /-impl-/ by
  have e := src_eq h 1
  rw [one_smul, one_mul, pd_const_vec, smul_zero, zero_add] at e
  dsimp only
  rw [h.base, conn_smul, tp_smul, smul_mv, ← src_tail h, e]
  rfl

lemma AlongAt.hamAt (h : AlongAt G (fun _ => m) T y d I s) :
    Coord.HamAt G (fun u => event (T u) (y u))
      (fun u => momentum G (fun _ => m) (T u) (y u))
      (d * tick G (fun _ => m) (T s) (y s)) I s := /-impl-/ by
  refine ⟨h.base, ?_⟩
  have e := h.coAt
  dsimp only at e
  rw [pd_const_vec, smul_zero] at e
  exact e

lemma AlongAt.nullAt (h : AlongAt G 0 T y d I s) :
    Coord.NullAt G (fun u => event (T u) (y u))
      (fun u => momentum G 0 (T u) (y u))
      (d * tick G 0 (T s) (y s)) I s := /-impl-/ by
  refine ⟨AlongAt.hamAt (m := 0) h, ?_⟩
  exact (inv_bil_cov h.good.metric.temporal h.good.rad.le).trans (neg_zero)

lemma AlongAt.parallel (h : AlongAt G (fun _ => m) T y d I s) :
    let μ := fun _ : X (n+1) => m
    Coord.CovAt G (event (T s) (y s))
      ((d * tick G μ (T s) (y s)) • velocity G μ (T s) (y s))
      (fun u => velocity G μ (T u) (y u)) 0 I s := /-impl-/
  h.hamAt.parallel h.good.metricAt_one

/-! ## Reduction -/

variable {x v p : ℝ → X (n+1)} {a : ℝ}

lemma alongAt_of_ham (hg : TemporalAt 2 G (x s)) (h : Coord.HamAt G x p a I s)
    (hb : (G (x s)).inv.bil (p s) (p s) = -m)
    (ht : 0 < (G (x s)).inv.mv (p s) 0) :
    AlongAt G (fun _ => m) (fun u => x u 0) (fun u => (X.tail (x u), X.tail (p u)))
      (a * (G (x s)).inv.mv (p s) 0) I s := /-impl-/ by
  let μ := fun _ : X (n+1) => m
  let t := x s 0
  let z := (X.tail (x s), X.tail (p s))
  let V := (G (x s)).inv.mv (p s)
  let d := a * V 0
  have ex : event t z = x s := X.cons_tail _
  have ep : momentum G μ t z = p s := by
    rw [momentum, ex]; exact cov_tail hg.temporal hb ht.le
  have ev : velocity G μ t z = V := by
    change (G _).inv.mv (momentum G μ t z) = _
    rw [ep, ex]
  have g : Good G μ t z :=
    ⟨by rwa [ex], contDiffAt_const, by rw [ex]; exact radicand_tail_pos hg.temporal hb ht.ne'⟩
  have e : d * tick G μ t z = a := by
    rw [g.tick_eq, ev]; exact mul_inv_cancel_right₀ ht.ne' _
  have b : d • event 1 (rhs G μ t z) = a • V := by rw [g.base, smul_smul, e, ev]
  have c := src_eq g d
  rw [e, ep, ex, pd_const_vec, smul_zero, zero_add] at c
  refine ⟨g, ?_, ?_⟩
  · est [h.deriv]
  · have k := PathEst.within_moves (hamAt_iff.mp h)
      (variation (fun q => (X.tail q.1, X.tail q.2)) _ _)
    change HasDerivWithinAt _ (X.tail (a • V), X.tail (a • (fullRhs G (x s, p s)).2)) _ _ at k
    rw [← b, ← c, X.tail_smul, X.tail_smul, src_tail g, event, X.tail_cons] at k
    exact k

lemma alongAt_of_null (hg : TemporalAt 2 G (x s)) (h : Coord.NullAt G x p a I s)
    (ht : 0 < (G (x s)).inv.mv (p s) 0) :
    AlongAt G 0 (fun u => x u 0) (fun u => (X.tail (x u), X.tail (p u)))
      (a * (G (x s)).inv.mv (p s) 0) I s := /-impl-/
  alongAt_of_ham (m := 0) hg h.toHamAt (by rw [h.null, neg_zero]) ht

/-- Reduced phase of a point and velocity. -/
def state (G : X (n+1) → Mat (n+1)) (x v : X (n+1)) : Phase n :=
  (X.tail x, X.tail ((G x).mv v))

lemma alongAt_of_geodesic (hg : TemporalAt 2 G (x s)) (h : Coord.Geodesic G x v I)
    (hs : s ∈ I) (hb : (G (x s)).bil (v s) (v s) = -m) (ht : 0 < v s 0) :
    AlongAt G (fun _ => m) (fun u => x u 0) (fun u => state G (x u) (v u)) (v s 0) I s := /-impl-/ by
  have g := (hg.of_le (show 1 ≤ 2 by decide)).metricAt
  have k := (hamAt_mv (x := x) (v := v) (a := 1) g).mpr (by
    rw [one_smul]
    exact ⟨h.deriv _ hs, h.parallel _ hs⟩)
  have e := alongAt_of_ham (m := m) hg k
    (by rw [← hg.temporal.isMetric.bil_inv_mv, inv_mv_mv g.det, hb])
    (by rw [inv_mv_mv g.det]; exact ht)
  rw [inv_mv_mv g.det, one_mul] at e
  exact e

/-! ## Affine parameter -/

/-- Integrated clock. -/
def affine (G : X (n+1) → Mat (n+1)) (μ : X (n+1) → ℝ) (s t : ℝ) (z : Phase n) : ℝ :=
  ∫ u in s..t, tick G μ u (flow G μ s u z)

def sliceTime (G : X (n+1) → Mat (n+1)) (μ : X (n+1) → ℝ) (s : ℝ) (z : Phase n) (a : ℝ) : ℝ :=
  Classical.epsilon fun t => Flows G μ s t z ∧ affine G μ s t z = a

lemma affine_self : affine G μ s s z = 0 := /-impl-/ by
  simp [affine]

-- begin internal

private lemma ct :
    ContinuousOn (fun u => tick G μ u (flow G μ s u z)) {t | Flows G μ s t z} :=
  continuousOn_of_forall_continuousAt fun _ (h : Flows ..) =>
    h.good.reg_tick.continuousAt.comp (f := fun u => (u, flow G μ s u z))
      (continuousAt_id.prodMk h.hasDerivAt.continuousAt)

private lemma Flows.t_integrable (h : Flows G μ s t z) (g : Flows G μ s u z) :
    IntervalIntegrable (fun v => tick G μ v (flow G μ s v z)) MeasureTheory.volume t u :=
  (ct.mono (ordConnected_flows.uIcc_subset h g)).intervalIntegrable

-- end internal

lemma Flows.affine_hasDerivAt (h : Flows G μ s t z) :
    HasDerivAt (fun u => affine G μ s u z) (tick G μ t (flow G μ s t z)) t := /-impl-/
  (ct.integral_hasDerivWithinAt ordConnected_flows h.start.flows h).hasDerivAt
    (isOpen_flows.mem_nhds h)

lemma affine_mono : StrictMonoOn (fun t => affine G μ s t z) {t | Flows G μ s t z} := /-impl-/ by
  apply strictMonoOn_of_deriv_pos ordConnected_flows.convex
    (fun _ h => (Flows.affine_hasDerivAt h).continuousAt.continuousWithinAt)
  intro t ht
  have h : Flows G μ s t z := (show t ∈ _ from interior_subset ht)
  rw [h.affine_hasDerivAt.deriv]
  exact h.good.tick_pos

namespace Flows

variable (h : Flows G μ s t z)
include h

lemma affine_reg : CAt 1 (fun q => affine G μ q.1 q.2.1 q.2.2) (s, t, z) := /-impl-/ by
  let F (q : ℝ × ℝ × Phase n) := flow G μ q.1 q.2.1 q.2.2
  refine contDiffAt_intervalIntegral' (x := (s, t, z)) (k := 1) (f := (·.1)) (g := (·.2.1))
    (c := fun q => uncurry (tick G μ) (q.2, F (q.1.1, q.2, q.1.2.2)))
    (by fun_prop) (by fun_prop) (fun r hr => ?_)
  have g := h.mono hr
  have d : CAt 1 F (s, r, z) := g.reg
  change CAt 1 _ _
  est [g.good.reg_tick.lower (by decide : (1 : ℕ∞) ≤ 2)]

lemma affine_pos : 0 < affine G μ s t z ↔ s < t := /-impl-/ by
  simpa [affine_self] using affine_mono.lt_iff_lt h.start.flows h

lemma affine_trans (g : Flows G μ t u (flow G μ s t z)) :
    affine G μ s t z + affine G μ t u (flow G μ s t z) = affine G μ s u z := /-impl-/ by
  unfold affine
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.start.flows.t_integrable h)
    (h.t_integrable (h.trans g))]
  congr 1
  exact intervalIntegral.integral_congr fun v hv => by rw [h.flow_trans (g.mono hv)]

lemma affine_symm : affine G μ t s (flow G μ s t z) = -affine G μ s t z := /-impl-/ by
  have e := h.affine_trans h.symm
  rw [affine_self] at e
  exact eq_neg_of_add_eq_zero_right e

lemma sliceTime_affine : sliceTime G μ s z (affine G μ s t z) = t := /-impl-/ by
  have d := Classical.epsilon_spec
    (show ∃ u, Flows G μ s u z ∧ affine G μ s u z = affine G μ s t z from ⟨t, h, rfl⟩)
  exact affine_mono.injOn d.1 h d.2

lemma sliceTime_deriv :
    HasDerivAt (sliceTime G μ s z) (velocity G μ t (flow G μ s t z) 0)
      (affine G μ s t z) := /-impl-/ by
  have c : CAt 1 (fun u => affine G μ s u z) t := h.affine_reg.right.left
  have d := c.hasStrictDerivAt (by simp)
  rw [h.affine_hasDerivAt.deriv] at d
  have ne := h.good.tick_pos.ne'
  have E : ∀ᶠ u in 𝓝 t, sliceTime G μ s z (affine G μ s u z) = u := by
    filter_upwards [isOpen_flows.mem_nhds h] with u hu
    exact sliceTime_affine hu
  rw [← inv_inv (velocity G μ t _ 0), ← h.good.tick_eq]
  exact (d.to_local_left_inverse ne E).hasDerivAt

lemma sliceTime_mem (ha : a ∈ uIcc 0 (affine G μ s t z)) :
    sliceTime G μ s z a ∈ uIcc s t ∧ affine G μ s (sliceTime G μ s z a) z = a := /-impl-/ by
  have c : ContinuousOn (fun u => affine G μ s u z) (uIcc s t) :=
    fun _ hu => (h.mono hu).affine_hasDerivAt.continuousAt.continuousWithinAt
  obtain ⟨v, hv, rfl⟩ := intermediate_value_uIcc c (show a ∈ _ by rwa [affine_self])
  rw [(h.mono hv).sliceTime_affine]
  exact ⟨hv, rfl⟩

end Flows

lemma Flows.geodesic (h : Flows G (fun _ => m) s t z) :
    let μ := fun _ : X (n+1) => m
    let T := sliceTime G μ s z
    Coord.Geodesic G (fun a => event (T a) (flow G μ s (T a) z))
      (fun a => velocity G μ (T a) (flow G μ s (T a) z))
      (uIcc 0 (affine G μ s t z)) := /-impl-/ by
  intro μ T
  let w a := flow G μ s (T a) z
  let d a := velocity G μ (T a) (w a) 0
  let I := uIcc 0 (affine G μ s t z)
  have k (a) (ha : a ∈ I) : AlongAt G μ T w (d a) I a := by
    obtain ⟨ha', e⟩ := h.sliceTime_mem ha
    have g : Flows G μ s (T a) z := h.mono ha'
    have k := g.sliceTime_deriv
    change affine G μ s (T a) z = a at e
    rw [e] at k
    exact ⟨g.good, k.hasDerivWithinAt, (g.hasDerivAt.scomp a k).hasDerivWithinAt⟩
  have f (a) (ha : a ∈ I) : d a * tick G μ (T a) (w a) = 1 := by
    rw [(k a ha).good.tick_eq]
    exact mul_inv_cancel₀ (k a ha).good.velocity_pos.ne'
  constructor
  · intro a ha
    have b := (k a ha).base
    rw [f a ha, one_smul] at b
    exact b
  · intro a ha
    have b : CovAt _ _ ((d a * tick G μ (T a) (w a)) • _) _ _ _ _ := (k a ha).parallel
    rw [f a ha, one_smul] at b
    exact b

lemma event_state (x v : X (n+1)) : event (x 0) (state G x v) = x := /-impl-/
  X.cons_tail x

lemma velocity_state {x v : X (n+1)} (hg : Temporal (G x)) (hb : (G x).bil v v = -μ x)
    (ht : 0 ≤ v 0) : velocity G μ (x 0) (state G x v) = v := /-impl-/ by
  rw [velocity, event_state]; exact vel_tail hg hb ht

section

variable (h : Coord.Geodesic G x v (uIcc s t))
  (hg : ∀ u ∈ uIcc s t, TemporalAt 2 G (x u))
  (hb : (G (x s)).bil (v s) (v s) = -m) (ht : ∀ u ∈ uIcc s t, 0 < v u 0)
include h hg hb ht

/-- A geodesic is a ray trajectory (including the raised full momentum). -/
lemma flow_on_geodesic {u : ℝ} (hu : u ∈ uIcc s t) :
    let μ := fun _ : X (n+1) => m
    let z := state G (x s) (v s)
    let y := flow G μ (x s 0) (x u 0) z
    Flows G μ (x s 0) (x u 0) z ∧
      y = state G (x u) (v u) ∧ velocity G μ (x u 0) y = v u := /-impl-/ by
  intro μ z y
  have b (u) (hu : u ∈ uIcc s t) :=
    (h.bil (fun w hw => ((hg w hw).of_le (by decide)).metricAt)
      ordConnected_uIcc left_mem_uIcc hu).trans hb
  have k (u) (hu : u ∈ uIcc s t) := alongAt_of_geodesic (hg u hu) h hu (b u hu) (ht u hu)
  obtain ⟨f, e⟩ := flow_along_ord ordConnected_uIcc left_mem_uIcc hu (fun w hw => ⟨_, k w hw⟩)
  refine ⟨f, e, ?_⟩
  unfold y
  rw [e, velocity_state (hg u hu).temporal (b u hu) (ht u hu).le]

/-- Also recovering the affine parameter. -/
lemma flow_of_geodesic :
    let μ := fun _ : X (n+1) => m
    let z := state G (x s) (v s)
    Flows G μ (x s 0) (x t 0) z ∧
      flow G μ (x s 0) (x t 0) z = state G (x t) (v t) ∧
      affine G μ (x s 0) (x t 0) z = t - s := /-impl-/ by
  intro μ z
  obtain ⟨c, e, -⟩ := flow_on_geodesic h hg hb ht right_mem_uIcc
  refine ⟨c, e, ?_⟩
  have p := PathInt.const (fun u => affine G μ (x s 0) (x u 0) z - u)
    (ordConnected_uIcc (a := s) (b := t)) left_mem_uIcc right_mem_uIcc (by
      intro u hu
      obtain ⟨g, -, E⟩ := flow_on_geodesic h hg hb ht hu
      have a := g.affine_hasDerivAt
      rw [g.good.tick_eq, E] at a
      have d := PathEst.within_eval (h.deriv u hu) 0
      simpa [(ht u hu).ne'] using! (a.comp_hasDerivWithinAt u d).sub
        (hasDerivWithinAt_id _ _))
  rw [affine_self] at p
  exact sub_eq_iff_eq_add.mp p |>.trans (by ring)

end

/-! ## Null rays under spacetime chart changes -/

/-- Image extended phase under a spacetime map, via full momentum. -/
def extMap (G : X (n+1) → Mat (n+1)) (F : X (n+1) → X (n+1))
    (w : ℝ × Phase n) : ℝ × Phase n :=
  let x := event w.1 w.2
  (F x 0, X.tail (F x), X.tail ((jac F x).inv.tp.mv (momentum G 0 w.1 w.2)))

variable {F : X (n+1) → X (n+1)} {G' : X (n+1) → Mat (n+1)}

-- begin internal

private lemma ext_det {x : X (n+1)} (hg : Temporal (G x))
    (he : G x = pullMetric F G' x) : (jac F x).det ≠ 0 := by
  have d := hg.isMetric.det
  rw [he, pullMetric, det_pull] at d
  intro h
  simp [h] at d

private lemma ext_vel
    (he : G (event t z) = pullMetric F G' (event t z))
    (hd : (jac F (event t z)).det ≠ 0) :
    (G' (F (event t z))).inv.mv ((jac F (event t z)).inv.tp.mv (momentum G 0 t z)) =
      (jac F (event t z)).mv (velocity G 0 t z) := by
  change _ = mv _ ((G (event t z)).inv.mv (momentum G 0 t z))
  rw [he, pullMetric, inv_pull, pull, tp_tp, mm_mv, mm_mv, mv_inv_mv hd]

-- end internal

lemma extMap_kin
    (hg : Temporal (G (event t z))) (hz : z.2 ≠ 0)
    (hg' : Temporal (G' (F (event t z))))
    (he : G (event t z) = pullMetric F G' (event t z))
    (hp : 0 < (jac F (event t z)).mv (velocity G 0 t z) 0) :
    let a := extMap G F (t, z)
    a.2.2 ≠ 0 ∧
    (jac F (event t z)).tp.mv (momentum G' 0 a.1 a.2) = momentum G 0 t z ∧
    velocity G' 0 a.1 a.2 = (jac F (event t z)).mv (velocity G 0 t z) := /-impl-/ by
  intro a
  have hd := ext_det hg he
  have u := ext_vel he hd
  let p := (jac F (event t z)).inv.tp.mv (momentum G 0 t z)
  have b : (G' (F (event t z))).inv.bil p p = -0 := by
    unfold p
    rw [← pull_bil, ← inv_pull]
    change (pullMetric F G' _).inv.bil _ _ = _
    rw [← he]
    exact inv_bil_cov hg ((radicand_zero_pos hg).mpr hz).le
  have k : 0 < (G' (F (event t z))).inv.mv p 0 := by unfold p; rwa [u]
  have e : event a.1 a.2 = F (event t z) := X.cons_tail _
  have m : momentum G' 0 a.1 a.2 = p := by
    rw [momentum, e]
    change cov _ 0 (X.tail p) = _
    exact cov_tail hg' b k.le
  have r := (radicand_zero_pos hg').mp (radicand_tail_pos hg' b k.ne')
  refine ⟨r, ?_, ?_⟩
  · rw [m]
    unfold p
    rw [tp_inv, mv_inv_mv (by rwa [det_tp])]
  · change (G' (event a.1 a.2)).inv.mv (momentum G' 0 a.1 a.2) = _
    rw [m, e]
    exact u

lemma extMap_reg {k : ℕ∞} (hg : TemporalAt k G (event t z)) (hz : z.2 ≠ 0)
    (hf : CAt (k+1) F (event t z)) (hd : (jac F (event t z)).det ≠ 0) :
    CAt k (extMap G F) (t, z) := /-impl-/ by
  have m : CAt k (fun q => momentum G 0 q.1 q.2) (t, z) := by
    have h := H_reg hg.temporal (μ := 0) ((radicand_zero_pos hg.temporal).mpr hz) hg.smooth
      contDiffAt_const
    unfold uncurry H at h
    unfold momentum cov
    est
  unfold extMap event
  dsimp only
  unfold event at hf hd
  have j : CAt k (fun y => jac F (X.cons y.1 y.2.1)) (t, z) := by est [jac_reg hf]
  est [(j.matInv hd).tp.mv m]

lemma extMap_rhs (h : Good G 0 t z)
    (hf : CAt 2 F (event t z)) (hg' : TemporalAt 2 G' (F (event t z)))
    (he : G (event t z) = pullMetric F G' (event t z))
    (he' : fderiv ℝ G (event t z) = fderiv ℝ (pullMetric F G') (event t z))
    (hp : 0 < (jac F (event t z)).mv (velocity G 0 t z) 0) :
    let a := extMap G F (t, z)
    let c := (jac F (event t z)).mv (event 1 (rhs G 0 t z)) 0
    fderiv ℝ (extMap G F) (t, z) (1, rhs G 0 t z) =
      (c, c • rhs G' 0 a.1 a.2) := /-impl-/ by
  obtain ⟨y, b, rfl⟩ : ∃ y, AlongAt G 0 id y 1 univ t ∧ y t = z :=
    ⟨_, h.flows.along, flow_self⟩
  intro a c
  have hd := ext_det h.metric.temporal he
  have e := ext_vel he hd
  have k := (b.nullAt.congr_metric he he').map hf hd
    ((hg'.of_le (by decide)).metricAt)
  rw [← e] at hp
  have r := alongAt_of_null hg' k hp
  have ce : (1 * tick G 0 t (y t)) * (G' (F (event t (y t)))).inv.mv
      ((jac F (event t (y t))).inv.tp.mv (momentum G 0 t (y t))) 0 = c := by
    rw [one_mul, e]
    unfold c
    rw [h.base, mv_smul]
    rfl
  have d : HasDerivWithinAt (fun u => extMap G F (u, y u))
      (c, c • rhs G' 0 a.1 a.2) univ t := by
    rw [← ce]
    exact r.pair
  have p := PathEst.within_moves b.pair (Moves.of_diff
    (extMap_reg (k := 1) (h.metric.of_le (by decide)) h.snd_ne hf hd).diff1)
  rw [one_smul] at p
  exact (hasDerivWithinAt_univ.mp p).unique (hasDerivWithinAt_univ.mp d)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray
