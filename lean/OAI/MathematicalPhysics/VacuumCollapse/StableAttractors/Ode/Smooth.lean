module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint

-- internal

/-!
# Smooth flow and derivatives

`joint_flow` gives joint C^k dependence of the endpoint map `(s,t,x) ↦ flow v s t x`
under matching hypotheses on the vector field along the reference trajectory.

Here k is positive and we allow an additional *continuous* parameter p;
see `Joint` for the precise smoothness class and API.
`joint_flow_param` also allows a smooth parameter a. There are
simpler versions (`Flows.contDiffAt`, `Flows.joint`) without parameters,
also for k zero. In all cases the actual heavy lifting is done by
`endpoint`, carefully set up to support all the variants
via straightforward (if notationally unpleasant) applications.

Finally we deduce a formula for the initial-time derivative
(`Flows.hasDerivAt_left`) assuming spatial regularity. See Variation
for the initial-state derivative and nonlinear Duhamel formula.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode

open scoped Accelerate FastAdditive

public noncomputable section

set_option autoImplicit false

open Filter Function Set
open scoped Topology

variable {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {p : P} {k : ℕ∞} {s t : ℝ} {x : E}

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A] {a : A}

-- begin internal

omit [CompleteSpace E] in
private theorem joint_line {r : uIcc (0 : ℝ) 1} {s t : P × uIcc (0 : ℝ) 1 → E → ℝ}
    (hs : Joint k s (p, r) x) (ht : Joint k t (p, r) x) :
    Joint k (fun q y => line (s q y) (t q y) q.2) (p, r) x := by
  have hr : Joint k (fun q _ => (q.2 : ℝ)) (p, r) x := joint_const_space' (by fun_prop)
  exact ((joint_const.sub hr).mul hs).add (hr.mul ht)

-- end internal

/-- Dependence on parameters, including smooth dependence on both times. -/
theorem joint_flow_param {v : P → A → ℝ → E → E} (hk : 1 ≤ k)
    (h : Flows (v p a) s t x)
    (hv : ∀ r ∈ uIcc s t,
      Joint k (fun p (z : A × ℝ × E) => v p z.1 z.2.1 z.2.2)
        p (a, r, flow (v p a) s r x)) :
    Joint k (fun p (z : A × ℝ × ℝ × E) =>
      flow (v p z.1) z.2.1 z.2.2.1 z.2.2.2) p (a, s, t, x) ∧
    (∀ᶠ q : P × A × ℝ × ℝ × E in 𝓝 (p, a, s, t, x),
      Flows (v q.1 q.2.1) q.2.2.1 q.2.2.2.1 q.2.2.2.2) := /-impl-/ by
  apply endpoint (k := k) (p := p) (a := (a, s, t, x))
    (v := fun q => v q.1 q.2.1)
    (s := fun q => q.2.2.1) (t := fun q => q.2.2.2.1) (x := fun _ z => z.2.2.2)
    (by fun_prop) (by fun_prop)
    (joint_id.snd.snd.fst.sub joint_id.snd.fst)
    joint_id.snd.snd.snd h
  · intro r hr
    apply nice_of_joint
    refine (((hv r hr).of_le hk).param' (q := ((p, a, s, t, x), r)) continuous_fst.fst).comp
      (f := fun q y => (q.1.2.1, q.2, y)) ?_
    exact (joint_const_space' continuous_fst.snd.fst).prodMk
      ((joint_const_space' continuous_snd).prodMk joint_id)
  · intro r
    refine ((hv _ (line_mem _ _ r.property)).param' (q := (p, r)) continuous_fst).comp
      (x := ((a, s, t, x), _)) (f := fun q z => (z.1.1, line z.1.2.1 z.1.2.2.1 q.2, z.2)) ?_
    exact joint_id.fst.fst.prodMk
      ((joint_line joint_id.fst.snd.fst joint_id.fst.snd.snd.fst).prodMk joint_id.snd)

/-- Joint continuity of derivatives. -/
theorem joint_flow {v : P → ℝ → E → E} (hk : 1 ≤ k)
    (h : Flows (v p) s t x)
    (hv : ∀ r ∈ uIcc s t,
      Joint k (fun p => uncurry (v p)) p (r, flow (v p) s r x)) :
    Joint k (fun p (z : ℝ × ℝ × E) => flow (v p) z.1 z.2.1 z.2.2) p (s, t, x) ∧
    (∀ᶠ q : P × ℝ × ℝ × E in 𝓝 (p, s, t, x),
      Flows (v q.1) q.2.1 q.2.2.1 q.2.2.2) := /-impl-/ by
  obtain ⟨j, hf⟩ := joint_flow_param (p := p) (a := (0 : ℝ)) (s := s) (t := t) (x := x)
    (v := fun p _ => v p) hk h (fun r hr =>
      (hv r hr).comp (f := fun _ z => z.2) (x := (0, r, flow (v p) s r x)) joint_id.snd)
  have hc : ContinuousAt (fun q => (q.1, (0 : ℝ), q.2)) (p, s, t, x) := by fun_prop
  exact ⟨j.comp (f := fun _ z => (0, z)) (joint_const.prodMk joint_id), hc.eventually hf⟩

variable {v : ℝ → E → E}

theorem Flows.contDiffAt (h : Flows v s t x)
    (hv : ∀ r ∈ uIcc s t, ContDiffAt ℝ k (uncurry v) (r, flow v s r x)) :
    ContDiffAt ℝ k (fun z : ℝ × ℝ × E => flow v z.1 z.2.1 z.2.2) (s, t, x) := /-impl-/ by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [WithTop.coe_zero, contDiffAt_zero]
    exact ⟨_, h.eventually, fun _ h => (Flows.continuousAt h).continuousWithinAt⟩
  exact (joint_flow (p := ()) (v := fun _ => v) (s := s) (t := t) (x := x)
    (Order.one_le_iff_ne_zero.mpr hk) h (fun r hr => joint_const_param (hv r hr))).1.contDiffAt

theorem Flows.joint (h : Flows v s t x)
    (hv : ∀ r ∈ uIcc s t, Joint k v r (flow v s r x)) :
    Joint k (fun q : ℝ × ℝ => flow v q.1 q.2) (s, t) x := /-impl-/ by
  exact (h.core hv).1

theorem Flows.contDiffAt_x (h : Flows v s t x)
    (hv : ∀ r ∈ uIcc s t, Joint k v r (flow v s r x)) :
    ContDiffAt ℝ k (flow v s t) x := /-impl-/ by
  exact (h.joint hv).contDiffAt

/-! ### Derivative in the initial time -/

-- begin internal

omit [CompleteSpace E] in
/-- Difference along two intersecting paths. No time derivative needed. -/
private theorem inc {f : ℝ → E → E} {y z : ℝ → E} {b c : E} {I : Set ℝ}
    (hf : Joint 1 f s (y s))
    (hy : HasDerivWithinAt y b I s) (hz : HasDerivWithinAt z c I s) (he : z s = y s) :
    HasDerivWithinAt (fun r => f r (y r) - f r (z r)) (fderiv ℝ (f s) (y s) (b - c)) I s := by
  let L := fderiv ℝ (f s) (y s)
  have ho : (fun r => y r - z r) =O[𝓝[I] s] fun r => r - s := by
    simpa [he] using (hy.sub hz).differentiableWithinAt.isBigO_sub
  have h : HasDerivWithinAt (fun r => f r (y r) - f r (z r) - L (y r - z r)) 0 I s := by
    rw [hasDerivWithinAt_iff_isLittleO]
    simp only [he, sub_self, map_zero, sub_zero, smul_zero]
    refine Asymptotics.IsLittleO.trans_isBigO ?_ ho
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have ht : Tendsto (fun r => (r, y r, z r)) (𝓝[I] s) (𝓝 (s, y s, y s)) := by
      simpa only [id_eq, he] using
        (continuousWithinAt_id.prodMk (hy.continuousWithinAt.prodMk hz.continuousWithinAt)).tendsto
    refine ht.eventually (eventually_norm_image_sub_le (f := f) (fun _ => L) ?_)
    filter_upwards [hf.eventually (by simp),
      hf.continuousAt_fderiv.eventually (Metric.closedBall_mem_nhds L hε)] with q hj hd
    exact ⟨hj.differentiableAt, by rw [← dist_eq_norm_sub]; exact hd⟩
  simpa only [Pi.add_def, Pi.sub_def, comp_apply, sub_add_cancel, zero_add, L] using
    h.add (L.hasFDerivAt.comp_hasDerivWithinAt s (hy.sub hz))

-- end internal

/-- Differentiate in the initial time along a path of initial values. -/
theorem Flows.deriv_path {y : ℝ → E} {b : E} {I : Set ℝ}
    (h : Flows v s t (y s)) (hj : Joint 1 (fun r => flow v r t) s (y s))
    (hy : HasDerivWithinAt y b I s) :
    HasDerivWithinAt (fun r => flow v r t (y r))
      (fderiv ℝ (flow v s t) (y s) (b - v s (y s))) I s := /-impl-/ by
  let z r := flow v s r (y s)
  have hz : HasDerivWithinAt z (v s (y s)) I s := by
    simpa using h.start.flows.hasDerivAt.hasDerivWithinAt (s := I)
  refine ((inc hj hy hz flow_self).add_const (flow v s t (y s))).congr_of_eventuallyEq ?_
    (by simp [z])
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_flows.mem_nhds h.start.flows)] with r hr
  simp [z, Flows.flow_change hr h]

theorem Flows.hasDerivAt_left (h : Flows v s t x)
    (hv : ∀ r ∈ uIcc s t, Joint 1 v r (flow v s r x)) :
    HasDerivAt (fun s => flow v s t x)
      (-fderiv ℝ (flow v s t) x (v s x)) s := /-impl-/ by
  have hj := (h.joint hv).param' (q := s) (g := fun r => (r, t))
    (continuous_id.prodMk continuous_const)
  simpa using hasDerivWithinAt_univ.mp (Flows.deriv_path (y := fun _ => x) h hj
    (hasDerivWithinAt_const ..))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode
