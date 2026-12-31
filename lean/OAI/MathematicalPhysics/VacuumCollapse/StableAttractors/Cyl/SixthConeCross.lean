module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeSwitch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Lift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bridge

-- internal

/-!
# Overlap switch identities for null rays

Two time coordinates; the `cross` between spacetime charts mixes space and time.
On overlap, the switch in `Switch` is exactly `Ray.extMap`, extending `cross`
by pushing the full covector forward and reading its spatial components.
(The two formulas use respectively the Jacobian of the inverse and the inverse
Jacobian.) We get the kinematic identities and regularity, preservation of
`Ray.theta` (Poincaré–Cartan form) and correspondence of flows, including
positive time reparametrization on segments. Here `t,u` denote initial and final
time in the starting chart, not necessarily vertex or prescribed exit.

We use smoothness of `cross` on a slightly larger radial interval than the
actual overlap; the metric matching itself needs no such margin, as we can
differentiate that equality even at the overlap boundary by uniqueness.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Ray Function Set Filter Topology
open Mat -- internal

/-- Time coordinate on the opposite side at the given event. -/
def crossTime (s : Side) (t : ℝ) (z : Phase 3) : ℝ := cross s (event t z) 0

lemma event_crossPhase (g : Pair) (s : Side) (t : ℝ) (z : Phase 3) :
    event (crossTime s t z) (crossPhase g s t z) = cross s (event t z) := /-impl-/
  X.cons_tail _

lemma crossPhase_dil (g : Pair) (s : Side) (t : ℝ) (z : Phase 3) {a : ℝ} (ha : 0 ≤ a) :
    crossPhase g s t (dil a z) = dil a (crossPhase g s t z) := /-impl-/ by
  unfold crossPhase dil
  dsimp only
  rw [show event t (z.1, a • z.2) = event t z by rfl, cov_dil_null _ ha, mv_smul, X.tail_smul]

variable {g : Pair} {s : Side} {t u : ℝ} {z : Phase 3} {k : ℕ∞}

lemma crossTime_reg (s : Side) (hx : event t z ∈ over) :
    CAt ⊤ (uncurry (crossTime s)) (t, z) := /-impl-/ by
  have h := (cross_cAt (s := s) (k := ⊤) (over_rad hx).1).chain
    (f := uncurry event) (x := (t, z)) (event_reg t z)
  exact contDiffAt_pi.mp h 0

namespace Good

section

variable (hg : Good k g) (s : Side) (hx : event t z ∈ over)
include hg hx

-- begin internal

private lemma here : TemporalAt k (g s) (event t z) :=
  hg.good _ _ (over_subset hx)

private lemma there : TemporalAt k (g s.other) (cross s (event t z)) :=
  hg.good _ _ (over_subset (cross_over hx))

private lemma positive (hz : z.2 ≠ 0) :
    0 < (jac (cross s) (event t z)).mv (velocity (g s) 0 t z) 0 := by
  have hl := lightlike_vel (hg.here s hx).temporal hz
  apply (hg.there s hx).temporal.coord_pos (hg.future hx hl.future)
  rw [← mv_zero (jac _ _)]
  exact (mv_injective (cross_det (over_rad hx))).ne hl.ne

omit hg in
private lemma cross_germ :
    extMap (g s) (cross s) =ᶠ[𝓝 (t, z)]
      (fun q => (crossTime s q.1 q.2, crossPhase g s q.1 q.2)) := by
  filter_upwards [(event_reg t z).continuousAt.eventually
    (continuous_rad.continuousAt.eventually (isOpen_Ioo.mem_nhds (over_rad hx)))] with q h
  dsimp only [extMap]
  unfold uncurry at h
  rw [cross_inv h]
  rfl

private lemma kinematics :
    let u := crossTime s t z
    let w := crossPhase g s t z
    let J := jac (cross s) (event t z)
    (z.2 ≠ 0 → w.2 ≠ 0) ∧
      J.tp.mv (Ray.momentum (g s.other) 0 u w) = Ray.momentum (g s) 0 t z ∧
      velocity (g s.other) 0 u w = J.mv (velocity (g s) 0 t z) := by
  by_cases p : z.2 ≠ 0
  · have d := extMap_kin (hg.here s hx).temporal p (hg.there s hx).temporal
      (hg.agree_side s hx) (hg.positive s hx p)
    rw [(cross_germ s hx).self_of_nhds] at d
    exact ⟨fun _ => d.1, d.2⟩
  · intro u w J
    have hp := not_ne_iff.mp p
    have b : w.2 = 0 := by simp [w, crossPhase, hp, cov_zero_zero]
    refine ⟨fun h => (p h).elim, ?_, ?_⟩ <;> simp [Ray.momentum, velocity, vel, b, hp, cov_zero_zero]

-- end internal

lemma crossPhase_momentum :
    (jac (cross s) (event t z)).tp.mv
      (Ray.momentum (g s.other) 0 (crossTime s t z) (crossPhase g s t z)) =
    Ray.momentum (g s) 0 t z := /-impl-/
  (hg.kinematics s hx).2.1

lemma crossPhase_velocity :
    velocity (g s.other) 0 (crossTime s t z) (crossPhase g s t z) =
      (jac (cross s) (event t z)).mv (velocity (g s) 0 t z) := /-impl-/
  (hg.kinematics s hx).2.2

lemma crossPhase_crossPhase :
    crossPhase g s.other (crossTime s t z) (crossPhase g s t z) = z := /-impl-/ by
  let u := crossTime s t z
  let w := crossPhase g s t z
  let y := cross s.other (event u w)
  change (X.tail y, X.tail ((jac (cross s.other.other) y).tp.mv
    (Ray.momentum (g s.other) 0 u w))) = z
  have e : y = event t z := by unfold y u w; rw [event_crossPhase, cross_cross (over_rad hx)]
  rw [e, Side.other_other]
  unfold u w
  rw [hg.crossPhase_momentum s hx, Ray.momentum, cov, X.tail_cons, event, X.tail_cons]

lemma crossPhase_snd_ne (hz : z.2 ≠ 0) : (crossPhase g s t z).2 ≠ 0 := /-impl-/
  (hg.kinematics s hx).1 hz

lemma crossPhase_reg (hz : z.2 ≠ 0) : CAt k (uncurry (crossPhase g s)) (t, z) := /-impl-/ by
  have d := extMap_reg (hg.here s hx) hz (cross_cAt (over_rad hx).1)
    (cross_det (s := s) (over_rad hx))
  exact (d.congr_of_eventuallyEq (cross_germ s hx).symm).snd

lemma crossPhase_theta (hz : z.2 ≠ 0) (hk : 1 ≤ k) (w : ℝ × Phase 3) :
    theta (g s.other) 0 (crossTime s t z) (crossPhase g s t z)
      (fderiv ℝ (uncurry (crossTime s)) (t, z) w,
       fderiv ℝ (uncurry (crossPhase g s)) (t, z) w) =
    theta (g s) 0 t z w := /-impl-/ by
  have d := Moves.id (t, z) w
  have l := (Moves.of_diff (v := w) ((crossTime_reg s hx).diff le_top)).cons
    (Moves.of_diff ((hg.crossPhase_reg s hx hz).diff hk)).fst
  have c : DifferentiableAt ℝ (cross s) (event t z) := (cross_cAt (over_rad hx).1).diff1
  have e := l.eq ((d.fst.cons d.snd.fst).trans (Moves.of_diff c))
    (.of_forall fun q => event_crossPhase g s q.1 q.2)
  have p := hg.crossPhase_momentum s hx
  unfold Ray.momentum at p
  rw [theta_cov, theta_cov, ← p, dotProduct_comm (Mat.mv _ _), dot_tp_mv]
  congr 1
  rw [jac_mv]
  exact e

end

variable (hg : Good k g) (hk : 2 ≤ k) (h : Segment (g s) t u z over)
include hg hk h

-- begin internal

private lemma cross_along (I : Set ℝ) :
    ∃ d > 0, AlongAt (g s.other) 0
      (fun v => crossTime s v (flow (g s) 0 t v z))
      (fun v => crossPhase g s v (flow (g s) 0 t v z))
      d I u := by
  let y v := flow (g s) 0 t v z
  let x := event u (y u)
  have hx : x ∈ over := h.mem
  have a : Ray.Good (g s) 0 u (y u) := h.flows.good
  have b := (hg.there s hx).of_le hk
  have c : CAt 2 (cross s) x := cross_cAt (over_rad hx).1
  have p := hg.positive s hx a.snd_ne
  have he : fderiv ℝ (g s) x = fderiv ℝ (pullMetric (cross s) (g s.other)) x := by
    have d := a.metric.smooth.diff (by decide)
    have e := (pullMetric_reg (k := 1) c (b.smooth.lower (by decide))).diff1
    exact (over_uniqueDiffOn _ hx).eq d.hasFDerivAt.hasFDerivWithinAt
      (e.hasFDerivAt.hasFDerivWithinAt.congr (fun _ hy => hg.agree_side s hy) (hg.agree_side s hx))
  have j := extMap_rhs a c b (hg.agree_side s hx) he p
  have r := (extMap_reg (a.metric.of_le (show 1 ≤ 2 by decide))
    a.snd_ne c (cross_det (over_rad hx))).diff1
  -- Now identify the switch with extMap as germs, and apply the chain rule.
  have germ := cross_germ (g := g) s hx
  rw [germ.self_of_nhds] at j
  have m := ((Moves.id u 1).pair (Moves.of_deriv h.flows.hasDerivAt)).trans
    ((Moves.of_diff r).congr germ.symm)
  dsimp only at j
  rw [j] at m
  refine ⟨_, ?_, ?_, m.fst.to_deriv.hasDerivWithinAt, m.snd.to_deriv.hasDerivWithinAt⟩
  · dsimp only
    rw [a.base, mv_smul]
    exact mul_pos a.tick_pos p
  · rw [good_null, event_crossPhase]
    exact ⟨b, hg.crossPhase_snd_ne s hx a.snd_ne⟩

private lemma along (v) (hv : v ∈ uIcc t u) :
    ∃ d, AlongAt (g s.other) 0
      (fun v => crossTime s v (flow (g s) 0 t v z))
      (fun v => crossPhase g s v (flow (g s) 0 t v z))
      d (uIcc t u) v := by
  obtain ⟨d, _, p⟩ := hg.cross_along hk (h.mono hv) (uIcc t u)
  exact ⟨d, p⟩

-- end internal

lemma cross_segment :
    Segment (g s.other) (crossTime s t z) (crossTime s u (flow (g s) 0 t u z))
      (crossPhase g s t z) over := /-impl-/ by
  simpa using segment_along (hg.along hk h) (fun v hv => by
    rw [event_crossPhase]; exact cross_over (h.stays v hv))

lemma cross_flow :
    flow (g s.other) 0 (crossTime s t z) (crossTime s u (flow (g s) 0 t u z))
      (crossPhase g s t z) =
    crossPhase g s u (flow (g s) 0 t u z) := /-impl-/ by
  simpa using (flow_along (hg.along hk h)).2

lemma crossTime_lt (htu : t < u) :
    crossTime s t z < crossTime s u (flow (g s) 0 t u z) := /-impl-/ by
  let f v := crossTime s v (flow (g s) 0 t v z)
  have a : StrictMonoOn f (uIcc t u) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    · intro v hv
      obtain ⟨_, p⟩ := hg.along hk h v hv
      exact p.time.continuousWithinAt
    · intro v hv
      obtain ⟨d, p, q⟩ := hg.cross_along hk (h.mono (interior_subset hv)) univ
      have e : HasDerivAt f d v := hasDerivWithinAt_univ.mp q.time
      rwa [e.deriv]
  simpa [f] using a left_mem_uIcc right_mem_uIcc htu

end Good

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
