module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Seed
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Smooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Killing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWitnessJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWitnessAction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalSolve

/-!
# No Killing field

As in `Geo.Witness.Action`, use scalar invariants with full-rank derivative to
kill a vector field locally, then continue the Killing equation. We have
*finite* regularity. We even rule out merely differentiable Killing fields:
first improve their regularity using a few short geodesics.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo

set_option autoImplicit false

open StableAttractors

open Set Filter Topology Real
open StableAttractors.Cyl

namespace Regularity

open scoped StableAttractors.Accelerate StableAttractors.FastAdditive

variable {d : ℕ}

/-- A differentiable Killing field for a C¹³ metric. -/
structure Data (g : X d → Mat d) (V : X d → X d) (D : Set (X d)) : Prop where
  isOpen : IsOpen D
  metric : ∀ {x}, x ∈ D → MetricAt 13 g x
  diff : ∀ {x}, x ∈ D → DifferentiableAt ℝ V x
  zero : ∀ {x}, x ∈ D → lie V g x = 0

/-! ## Short geodesics, and a conserved quantity -/

abbrev F (g : X d → Mat d) (_ : ℝ) := Coord.spray g

/-- Position / velocity flow from time zero. -/
abbrev go (g : X d → Mat d) := Ode.flow (F g) 0

variable {g : X d → Mat d} {V : X d → X d} {D : Set (X d)}
  (h : Data g V D) {x : X d} (hx : x ∈ D)

include h

namespace Data

theorem conserved_deriv {t : ℝ} {X' v : ℝ → X d} {I : Set ℝ}
    (loc : X' t ∈ D) (p : HasDerivWithinAt X' (v t) I t)
    (q : Coord.CovAt g (X' t) (v t) v 0 I t) :
    HasDerivWithinAt (fun s => (g (X' s)).bil (v s) (V (X' s))) 0 I t := by
  have m : MetricAt 1 g (X' t) := (h.metric loc).lower (by decide)
  refine (q.bil (Coord.covAt_nablaV p (h.diff loc)) m p).congr_deriv ?_
  rw [Mat.bil_zero_left, zero_add, m.isMetric.symm.bil, Mat.bil_eq_dot, dotProduct_comm]
  have e := (lie_bil_self m V (v t)).symm
  rw [h.zero loc, Mat.zero_bil] at e
  exact (mul_eq_zero.mp e).resolve_left two_ne_zero

include hx

theorem regular (v : X d) : CAt 12 (Function.uncurry (F g)) (0, x, v) :=
  (Coord.spray_reg (k := 12) (h.metric hx)).comp _ contDiffAt_snd

theorem flows (v : X d) : Ode.Flows (F g) 0 0 (x, v) :=
  (Ode.regular_of_contDiffAt (h.regular hx v) (by decide)).flows

theorem smooth (v : X d) : CAt 12 (Function.uncurry (go g)) (0, x, v) :=
  ((h.flows hx v).contDiffAt (k := 12) (by
    simpa only [uIcc_self, mem_singleton_iff, forall_eq, Ode.flow_self] using h.regular hx v)).comp
    (0, x, v) (contDiffAt_const.prodMk contDiffAt_id)

theorem flows_near (v : X d) :
    ∀ᶠ p in 𝓝 (0, x, v), Ode.Flows (F g) 0 p.1 p.2 :=
  (continuousAt_const.prodMk continuousAt_id).eventually (h.flows hx v).eventually

def reading (g : X d → Mat d) (V : X d → X d) (z : X d × X d) :=
  (g z.1).bil z.2 (V z.1)

theorem conserved (v : X d) :
    ∀ᶠ t in 𝓝 0, ∀ᶠ z in 𝓝 (x, v), reading g V (go g t z) = reading g V z := by
  have near : ∀ᶠ p in 𝓝 (0, x, v), (go g p.1 p.2).1 ∈ D := by
    have t := (h.smooth hx v).continuousAt.fst.tendsto
    simp only [Function.uncurry, go, Ode.flow_self] at t
    exact t.eventually (h.isOpen.eventually_mem hx)
  obtain ⟨r, hr, ok⟩ := Metric.eventually_nhds_iff.mp (near.and (h.flows_near hx v))
  filter_upwards [Metric.ball_mem_nhds 0 hr] with t ht
  filter_upwards [Metric.ball_mem_nhds (x, v) hr] with z hz
  have reg (s : ℝ) (hs : s ∈ Metric.ball 0 r) := ok (y := (s, z))
    (Prod.dist_eq.trans_lt (max_lt hs hz))
  have init : reading g V (go g 0 z) = reading g V z := congrArg _ Ode.flow_self
  refine Eq.trans (PathInt.const (fun s => reading g V (go g s z))
    (convex_ball _ _).ordConnected (Metric.mem_ball_self hr) ht ?_) init
  intro s hs
  have d := (reg s hs).2.hasDerivAt
  refine h.conserved_deriv (X' := fun t => (go g t z).1) (v := fun t => (go g t z).2)
    (reg s hs).1 d.hasDerivWithinAt.fst ?_
  rw [Coord.CovAt, zero_sub]
  exact d.hasDerivWithinAt.snd

/-! ## Hitting a fixed endpoint -/

/-- Initial-time derivative of the velocity-to-position map's Jacobian. -/
theorem jacobian (v : X d) :
    HasDerivAt (fun t => fderiv ℝ (fun w => (go g t (x, w)).1) v)
      (.id ℝ _) 0 := by
  have c : CAt 1 (fun p : ℝ × X d => (p.1, x, p.2)) (0, v) := by unfold CAt; fun_prop
  have reg : CAt 1 (fun p : ℝ × X d => go g p.1 (x, p.2)) (0, v) :=
    ((h.smooth hx v).of_le (by decide)).comp
      (f := fun p => (p.1, x, p.2)) (0, v) c
  rw [show ContinuousLinearMap.id ℝ (X d) =
      fderiv ℝ (fun w => (go g 0 (x, w)).2) v by simp [go]]
  refine Ode.hasDerivAt_fderiv (g := fun t w => (go g t (x, w)).2)
    (joint_of_contDiffAt reg.fst) (joint_of_contDiffAt reg.snd) ?_
  exact (c.continuousAt.eventually (h.flows_near hx v)).mono (fun _ hp => hp.hasDerivAt.fst)

theorem invertible (v : X d) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), (t⁻¹ • fderiv ℝ (fun w => (go g t (x, w)).1) v).IsInvertible := by
  have tend := (h.jacobian hx v).tendsto_slope_zero
  have c : (fun w => (go g 0 (x, w)).1) = fun _ => x := by simp [go]
  simp only [zero_add, c, fderiv_fun_const, Pi.zero_apply, sub_zero] at tend
  exact tend.eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨.refl .., rfl⟩)

/-- Any initial velocity extends to a regular vector field locally with
regular pairing against V: aim for a fixed endpoint and read the conserved
quantity there. -/
theorem probe (v : X d) :
    ∃ u : X d → X d, CAt 12 u x ∧ u x = v ∧ CAt 12 (fun y => (g y).bil (u y) (V y)) x := by
  have reg : ∀ᶠ t in 𝓝 (0 : ℝ), CAt 12 (go g t) (x, v) := by
    have e := (continuousAt_id.prodMk continuousAt_const).eventually
      ((h.smooth hx v).eventually (by decide))
    exact e.mono (fun t ht => ht.comp (x, v) (contDiffAt_const.prodMk contDiffAt_id))
  have ne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
  -- Fix short time such that final position is a local coordinate on initial velocities.
  obtain ⟨t, inv, nz, c, eq⟩ := ((h.invertible hx v).and
    (ne.and ((reg.and (h.conserved hx v)).filter_mono nhdsWithin_le_nhds))).exists
  have pos : CAt 12 (fun z => t⁻¹ • (go g t z).1) (x, v) := c.fst.const_smul _
  have diff : CAt 12 (fun w => (go g t (x, w)).1) v :=
    c.fst.comp v (contDiffAt_const.prodMk contDiffAt_id)
  -- Vary the initial point; choose velocity so the final position remains fixed.
  obtain ⟨u, cu, ux, target, _⟩ := pos.implicit_solution (by decide)
    (by rw [fderiv_fun_const_smul (diff.differentiableAt (by decide))]; exact inv)
  let o := (go g t (x, v)).1
  have start := contDiffAt_id.prodMk cu
  rw [← ux] at eq c
  have endReg : CAt 12 (fun y => (g o).bil (go g t (y, u y)).2 (V o)) x :=
    CAt.bil contDiffAt_const (c.comp (f := fun y => (y, u y)) x start).snd contDiffAt_const
  refine ⟨u, cu, ux, endReg.congr_of_eventuallyEq ?_⟩
  filter_upwards [start.continuousAt.eventually eq, target] with y conserved hit
  have same : (go g t (y, u y)).1 = o :=
    (smul_right_inj (inv_ne_zero nz)).mp hit
  rw [← same]
  exact conserved.symm

/-- A differentiable Killing field is at least C¹². -/
theorem boost : CAt 12 V x := by
  choose u c init pairing using fun i => h.probe hx (Mat.one d i)
  let A (y) : Mat d := fun i => u i y
  have reg : CAt 12 A x := contDiffAt_pi.mpr c
  have id : A x = Mat.one d := funext init
  have det : (A x).det ≠ 0 := by rw [id, Mat.det_one]; exact one_ne_zero
  simp only [Mat.bil_eq_dot] at pairing
  have rhs : CAt 12 (fun y => (A y).mv ((g y).mv (V y))) x := contDiffAt_pi.mpr pairing
  have m := ((h.metric hx).lower (by decide : (12 : ℕ∞) ≤ 13)).inv
  refine (m.reg.mv ((reg.matInv det).mv rhs)).congr_of_eventuallyEq ?_
  filter_upwards [reg.continuousAt (Mat.isOpen_det.mem_nhds det), h.isOpen.mem_nhds hx]
    with y hy loc
  rw [Mat.inv_mv_mv hy, Mat.inv_mv_mv (h.metric loc).det]

end Data
end Regularity

/-! ## Applying the witness test

Same proof as `HasWit.killing`, at finite
regularity (together with the regularity boost above).
-/

theorem killing {D : Set (X 4)} {g : GField} {V : X 4 → X 4} {x : X 4}
    (hc : IsPreconnected D) (h : Regularity.Data g V D)
    (hx : x ∈ D) (w : HasWit true g x) : ∀ y ∈ D, V y = 0 := by
  let Y (y) := (g y).mv (V y)
  have vanish : Y =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h.isOpen.mem_nhds hx,
      w.eventually ((h.metric hx).lower (by decide)).reg (h.metric hx).det]
      with y hy rank
    have e : lie V g =ᶠ[𝓝 y] fun _ => 0 :=
      (h.isOpen.eventually_mem hy).mono (fun _ hz => h.zero hz)
    have c : CAt 10 (lie V g) y := contDiffAt_const.congr_of_eventuallyEq e
    have : V y = 0 := by
      have m := h.metric hy
      apply rank.mv_injective
      rw [Mat.mv_zero, ← linWit_lie true (m.lower (by decide)) (h.boost hy),
        linWit_coeff true (m.lower (by decide)).reg m.det c,
        tape_congr e, tape_zero, map_zero]
    unfold Y
    rw [this, Mat.mv_zero]
  have c : COn 2 Y D := fun _ hz =>
    ((h.metric hz).lower (by decide)).reg.mv ((h.boost hz).lower (by decide))
  have c' : COn 1 (christ g) D := fun _ hz =>
    christ_reg ((h.metric hz).lower (by decide)).reg (h.metric hz).det
  intro y hy
  apply Mat.det_ne_iff.mp (h.metric hy).det
  rw [Mat.mv_zero]
  refine Killing.zero h.isOpen hc c c' ?_ hx vanish.self_of_nhds
    (fun i => by rw [pd_congr i vanish]; simp) y hy
  intro z hz i j
  unfold Y
  rw [Killing.strain_lie ((h.metric hz).lower (by decide)) ((h.boost hz).lower (by decide)),
    h.zero hz]
  simp

theorem rank_pull {g : GField} {x : X 4} {f : X 4 → X 4}
    (w : HasWit true (pullMetric f g) x) (hg : MetricAt 11 g (f x))
    (c : CAt 12 f x) (ne : (jac f x).det ≠ 0) :
    HasWit true g (f x) := by
  obtain ⟨A, h⟩ := w
  rw [witJac_pull true hg c ne, ← Mat.mm_assoc] at h
  have h' := congrArg (fun B : Mat 4 => B.mm (jac f x).inv) h
  beta_reduce at h'
  rw [Mat.mm_assoc, Mat.mm_inv ne, Mat.mm_one, Mat.one_mm] at h'
  exact ⟨(jac f x).mm A, by rw [Mat.mm_assoc, h', Mat.mm_inv ne]⟩

open StableAttractors.First

public theorem Seed.vacuumEcho {k : ℕ} (S : Seed k) :
    VacuumEcho k S.D S.g S.L := by
  apply S.vacuumEcho_of_killing
  intro V h
  have data : Regularity.Data S.g V S.D :=
    { isOpen := isOpen_domain
      metric := fun hx => (S.metric (domain_ne hx)).metricAt.lower (by decide)
      diff := fun hx => (h _ hx).1
      zero := fun hx => (h _ hx).2 }
  obtain ⟨t, w⟩ := S.signs.witness
  rw [phys_toPair] at w
  exact killing (connected_domain S.he).isPreconnected data (S.ray_mem t)
    (rank_pull w.hasWit ((data.metric (S.ray_mem t)).lower (by decide)) (pun_cAt _ _ _)
      (pun_det _ (tube_subset_chart (S.marked t))))

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo
