module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Smooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJointIntegral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFirstZero -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Smooth -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJointTools -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Primitive

-- internal

/-!
# Variations

Parameter derivatives of a solution satisfy the differentiated equation.
Proof: integrate to trade commuting derivatives for commuting a
derivative and an integral.

Applications:
* Variational equation for initial-state dependence: derivative of
  the flow is the linear propagator along the trajectory.
* Nonlinear Duhamel formula.

Also here: smooth parameter dependence for nonlinear and linear flows
(continuing Smooth.lean, which also has initial-time derivatives).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode

open scoped Accelerate FastAdditive

public noncomputable section

set_option autoImplicit false

open Filter Function Set
open scoped Topology

variable {E F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace E]
  {s t : ℝ} {x : E} {v : ℝ → E → E}

section Commute

variable {a : F} {f g : ℝ → F → E}

theorem hasDerivAt_iteratedFDeriv {n : ℕ} (hf : Joint n f t a) (hg : Joint n g t a)
    (h : ∀ᶠ z : ℝ × F in 𝓝 (t, a),
      HasDerivAt (fun t => f t z.2) (g z.1 z.2) z.1) :
    HasDerivAt (fun t => iteratedFDeriv ℝ n (f t) a)
      (iteratedFDeriv ℝ n (g t) a) t := /-impl-/ by
  obtain ⟨δ, hd, hh⟩ := Metric.mem_nhds_iff.mp
    (h.and ((hf.eventually (by simp)).and (hg.eventually (by simp))))
  let I := Metric.ball t δ
  have ht : t ∈ I := Metric.mem_ball_self hd
  have hi {r y} (hr : r ∈ I) (hy : y ∈ Metric.ball a δ) := hh (a := (r, y))
    (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hr hy)
  have hj {r} (hr : r ∈ I) := (hi hr (Metric.mem_ball_self (x := a) hd)).2
  have cg : ContinuousOn (fun r => iteratedFDeriv ℝ n (g r) a) I :=
    fun r hr => (((hj hr).2.continuousAt_iteratedFDeriv le_rfl).comp
      (x := r) (f := fun r => (r, a))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have ht' := Metric.isOpen_ball.mem_nhds ht
  -- Guide instance search for stronglyMeasurableAtFilter
  have : SecondCountableTopologyEither ℝ (F [×n]→L[ℝ] E) := ⟨.inl inferInstance⟩
  refine ((intervalIntegral.integral_hasDerivAt_right (a := t) (by simp)
    (cg.stronglyMeasurableAtFilter Metric.isOpen_ball _ ht) (cg.continuousAt ht')).add_const
      (iteratedFDeriv ℝ n (f t) a)).congr_of_eventuallyEq ?_
  filter_upwards [ht'] with u hu
  have sub : uIcc t u ⊆ I := (convex_ball t δ).ordConnected.uIcc_subset ht hu
  rw [← sub_eq_iff_eq_add, ← iteratedFDeriv_sub_apply
    (hj hu).1.contDiffAt hf.contDiffAt,
    ← iteratedFDeriv_intervalIntegral (fun r hr => (hj (sub hr)).2)]
  have he : (fun y => ∫ r in t..u, g r y) =ᶠ[𝓝 a] f u - f t := by
    filter_upwards [Metric.ball_mem_nhds a hd] with y hy
    have hc : ContinuousOn (fun r => g r y) (uIcc t u) :=
      fun r hr => ((hi (sub hr) hy).2.2.continuousAt.comp
        (x := r) (f := fun r => (r, y))
        (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => f r y)
      (fun r hr => (hi (sub hr) hy).1) hc.intervalIntegrable
  exact (he.symm.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds

/-- Commute a time derivative with a spatial fderiv under joint continuity.
Differentiability in time of spatial derivatives need not be assumed. -/
theorem hasDerivAt_fderiv (hf : Joint 1 f t a) (hg : Joint 1 g t a)
    (h : ∀ᶠ z : ℝ × F in 𝓝 (t, a),
      HasDerivAt (fun t => f t z.2) (g z.1 z.2) z.1) :
    HasDerivAt (fun t => fderiv ℝ (f t) a) (fderiv ℝ (g t) a) t := /-impl-/ by
  have he (v : F → E) :
      fderiv ℝ v a = continuousMultilinearCurryFin1 ℝ F E (iteratedFDeriv ℝ 1 v a) := by
    ext
    rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    rfl
  simp only [he]
  exact (continuousMultilinearCurryFin1 ℝ F E).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_iteratedFDeriv (n := 1) hf hg h)

end Commute

/-! ### Variational equation -/

namespace Flows

variable (h : Flows v s t x)
  (hv : ∀ r ∈ uIcc s t, Joint 1 v r (flow v s r x))
include h hv

-- begin internal

private theorem flow_joint : Joint 1 (fun r => flow v s r) t x :=
  (h.joint hv).param' (g := Prod.mk s) (q := t) (continuous_const.prodMk continuous_id)

-- end internal

theorem coeff_fderiv :
    Coeff (fun r => fderiv ℝ (v r) (flow v s r x)) s t := /-impl-/ by
  intro r hr
  have hj := (h.mono hr).flow_joint fun _ hu => hv _ (uIcc_subset_uIcc_left hr hu)
  have he : Joint 0 (fun u y => fderiv ℝ (v u) (flow v s u y)) r x :=
    ((hv r hr).fderiv (j := 0) le_rfl).comp
      (f := fun u => flow v s u) (hj.of_le bot_le)
  have g := (continuousAt_id.prodMk continuousAt_const).eventually (joint_zero_iff.mp he)
  exact contDiffAt_zero.mpr ⟨_, g, fun _ hu =>
    (hu.comp (f := fun u => (u, x)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt⟩

theorem hasDerivAt_fderiv :
    HasDerivAt (fun t => fderiv ℝ (flow v s t) x)
      ((fderiv ℝ (v t) (flow v s t x)).comp (fderiv ℝ (flow v s t) x)) t := /-impl-/ by
  have hf := h.flow_joint hv
  have hg := hv t right_mem_uIcc
  rw [← fderiv_comp x hg.differentiableAt hf.differentiableAt]
  refine Ode.hasDerivAt_fderiv hf (hg.comp (f := fun u => flow v s u) hf) ?_
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually h.eventually] with _ h
  exact h.hasDerivAt

theorem fderiv_eq_prop :
    fderiv ℝ (flow v s t) x =
      prop (fun r => fderiv ℝ (v r) (flow v s r x)) s t := /-impl-/ by
  symm
  refine (h.coeff_fderiv hv).flows_prop.flow_of_sol
    (z := fun r => fderiv ℝ (flow v s r) x) ?_ ?_
  · exact fun _ hu => ((h.mono hu).hasDerivAt_fderiv
      (fun _ hr => hv _ (uIcc_subset_uIcc_left hu hr))).hasDerivWithinAt
  · simp [show flow v s s = id from funext fun _ => flow_self]

theorem fderiv_isInvertible :
    (fderiv ℝ (flow v s t) x).IsInvertible := /-impl-/ by
  rw [h.fderiv_eq_prop hv]
  have ha := h.coeff_fderiv hv
  let A := fun r => fderiv ℝ (v r) (flow v s r x)
  refine ⟨.equivOfInverse (prop A s t) (prop A t s) ?_ ?_, rfl⟩
  · intro z
    rw [← ContinuousLinearMap.comp_apply, ha.prop_trans ha.symm, prop_self]
    rfl
  · intro z
    rw [← ContinuousLinearMap.comp_apply, ha.symm.prop_trans ha, prop_self]
    rfl

end Flows

/-! ### Parameter dependence

The propagator is a *universal smooth function of a path*: read
the coefficient along the affine-rescaled time interval, absorb
the signed interval length into the coefficient, apply `response`.
Smoothness is on the Banach space `C(I, E →L[ℝ] E)`: no time
regularity past continuity needed. To vary the endpoints smoothly
here, we do ask for joint regularity including time. We make the
factorization through path space explicit; used again in Cv. -/

section Param

variable [TopologicalSpace P] {k : ℕ∞} {p : P} {a : F}

omit [CompleteSpace E] in
theorem eventually_reg_param {A : P → F → ℝ → E}
    (h : ∀ r ∈ uIcc s t, Joint k (fun p => uncurry (A p)) p (a, r)) :
    ∀ᶠ q in 𝓝 (p, a, s, t),
      ∀ r ∈ uIcc q.2.2.1 q.2.2.2, ContDiffAt ℝ 0 (A q.1 q.2.1) r := /-impl-/ by
  refine eventually_all_uIcc continuousAt_snd.snd.fst continuousAt_snd.snd.snd fun r hr => ?_
  have g := ((h _ hr).of_le bot_le).eventually (by simp)
  filter_upwards [(continuousAt_fst.fst.prodMk (continuousAt_fst.snd.fst.prodMk
    continuousAt_snd)).eventually g] with q h
  exact h.contDiffAt.comp q.2 (contDiffAt_const.prodMk contDiffAt_id)

-- begin internal

attribute [local instance] compact_uIcc
local notation "I" => uIcc (0 : ℝ) 1

namespace Universal

-- Work in any Banach algebra (to use with the endomorphism algebra).

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

private def solve (A : ℝ → R) (s t) := flow (fun r y => A r * y) s t 1
private def response (B : C(I, R)) := solve (fun r => B (clamp 0 1 r)) 0 1

private def Fixed (B Y : C(I, R)) := 1 + prim 0 1 (B * Y) = Y

/-- The Volterra equation (`Fixed`) for a unit-interval coefficient B,
related by rescaling to A, has a solution. It reads off the same result
at time one as running the ODE of A from s to t. -/
private theorem fixed_spec {A : ℝ → R}
    (hA : ∀ r ∈ uIcc s t, ContDiffAt ℝ 0 A r) {B : C(I, R)}
    (hB : ∀ r : I, B r = (t - s) • A (line s t r)) :
    (∃ Y, Fixed B Y) ∧ ∀ Y, Fixed B Y → solve A s t = Y ⟨1, right_mem_uIcc⟩ := by
  let L := ContinuousLinearMap.mul ℝ R
  have h : Coeff (fun r => L (A r)) s t := fun r hr => L.contDiff.comp_contDiffAt r (hA r hr)
  have eq (Y : C(I, R)) (r : I) :
      (B * Y) r = (t - s) • L (A (line s t r)) (Y r) := by
    rw [ContinuousMap.mul_apply, hB, smul_mul_assoc]
    rfl
  have hy := (h.flows 1).sol
  have c : Continuous (line s t) :=
    continuous_iff_continuousAt.mpr fun _ => (deriv_line ..).continuousAt
  let Y : C(I, R) :=
    ⟨_, hy.continuousOn.comp_continuous (c.comp continuous_subtype_val) (fun r => line_mem _ _ r.2)⟩
  constructor
  · have := sol_prim (y := Y) (g := B * Y) hy (fun _ => rfl) (eq Y)
    rw [flow_self] at this
    exact ⟨Y, this⟩
  · exact fun Z hZ => (prim_sol (v := fun r => L (A r)) (x := 1) hZ (eq Z)
      (fun r => (h.mono left_mem_uIcc (line_mem _ _ r.2)).regular _)).2

private theorem response_spec (B : C(I, R)) :
    (∃ Y, Fixed B Y) ∧ ∀ Y, Fixed B Y → response B = Y ⟨1, right_mem_uIcc⟩ :=
  fixed_spec (fun _ _ => (contDiff_zero.mpr (B.continuous.comp continuous_clamp)).contDiffAt)
    (fun r => by simp [line, show clamp 0 1 r = r from Subtype.ext (clamp_mem r.2)])

/-- The Volterra integrand is multiplication in path space,
so Picard gives a locally smooth family of fixed points. -/
private theorem contDiff_response : ContDiff ℝ k (response (R := R)) := by
  refine contDiff_iff_contDiffAt.mpr fun B => ?_
  obtain ⟨Y, hY⟩ := (response_spec B).1
  obtain ⟨g, hg, -, he⟩ := picard (p := ()) (k := k) (a := B) (y := Y)
    (V := fun _ z => z.1 * z.2) (x := fun _ _ => 1)
    (show 0 < ‖B‖ + 1 by positivity) (joint_id.fst.mul joint_id.snd)
    joint_const (by
      filter_upwards [continuousAt_fst.snd.norm.eventually (ge_mem_nhds (lt_add_one _))]
        with q h r
      rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, dist_eq_norm_sub, dist_eq_norm_sub,
        ← mul_sub]
      exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right
        ((q.1.2.norm_coe_le_norm r).trans h) (norm_nonneg _))) hY
  let L : C(I, R) →L[ℝ] R := ContinuousMap.evalCLM ℝ ⟨1, right_mem_uIcc⟩
  apply (hg.post' L.contDiff).contDiffAt.congr_of_eventuallyEq
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he] with _ h
  exact (response_spec _).2 _ h

private def sample (A : F → ℝ → R) (r : ℝ) (z : F × ℝ × ℝ) :=
  (z.2.2 - z.2.1) • A z.1 (line z.2.1 z.2.2 r)

variable {A : P → F → ℝ → R}

/-- Factor through `response`. Curry `sample` in r to build the paths f. -/
private theorem factor
    (h : ∀ r ∈ uIcc s t, Joint k (fun p => uncurry (A p)) p (a, r)) :
    ∃ f : P → F × ℝ × ℝ → C(I, R), Joint k f p (a, s, t) ∧ ∀ᶠ q in 𝓝 (p, a, s, t),
      (∀ r : I, f q.1 q.2 r = sample (A q.1) r q.2) ∧
      solve (A q.1 q.2.1) q.2.2.1 q.2.2.2 = response (f q.1 q.2) := by
  have hs (r : I) : Joint k (fun q => sample (A q.1) q.2) (p, r) (a, s, t) := by
    refine (joint_id.snd.snd.sub joint_id.snd.fst).smul ?_
    refine ((h _ (line_mem _ _ r.2)).param' (q := (p, r)) continuous_fst).comp
      (x := (a, s, t)) (f := fun q z => (z.1, line z.2.1 z.2.2 q.2)) ?_
    exact joint_id.fst.prodMk (joint_line joint_id.snd.fst joint_id.snd.snd)
  obtain ⟨f, hf, e⟩ := joint_curry hs
  refine ⟨f, hf, ?_⟩
  filter_upwards [e, eventually_reg_param h] with q hB hA
  obtain ⟨⟨Y, hY⟩, he⟩ := response_spec (f q.1 q.2)
  exact ⟨hB, ((fixed_spec hA hB).2 Y hY).trans (he Y hY).symm⟩

private theorem joint_solve
    (h : ∀ r ∈ uIcc s t, Joint k (fun p => uncurry (A p)) p (a, r)) :
    Joint k (fun p (z : F × ℝ × ℝ) => solve (A p z.1) z.2.1 z.2.2) p (a, s, t) := by
  obtain ⟨f, hf, e⟩ := factor h
  exact (hf.post' contDiff_response).congr (e.mono fun _ hu => hu.2)

end Universal

-- end internal

/-- Joint C^k dependence of the propagator on parameters and times. -/
theorem joint_prop_param {A : P → F → ℝ → E →L[ℝ] E}
    (h : ∀ r ∈ uIcc s t, Joint k (fun p => uncurry (A p)) p (a, r)) :
    Joint k (fun p (z : F × ℝ × ℝ) => prop (A p z.1) z.2.1 z.2.2) p (a, s, t) := /-impl-/ by
  exact (Universal.joint_solve (A := A) h :)

theorem contDiffAt_prop_param {A : F → ℝ → E →L[ℝ] E}
    (h : ∀ r ∈ uIcc s t, ContDiffAt ℝ k (uncurry A) (a, r)) :
    ContDiffAt ℝ k (fun z : F × ℝ × ℝ => prop (A z.1) z.2.1 z.2.2) (a, s, t) := /-impl-/ by
  exact (joint_prop_param (p := ()) (s := s) (t := t) (a := a)
    (A := fun _ => A) (fun r hr => joint_const_param (h r hr))).contDiffAt

variable [CompleteSpace F]

theorem contDiffAt_flow_param {v : F → ℝ → E → E} (hk : 1 ≤ k)
    (h : Flows (v a) s t x)
    (hv : ∀ r ∈ uIcc s t, ContDiffAt ℝ k
      (fun z : F × ℝ × E => v z.1 z.2.1 z.2.2) (a, r, flow (v a) s r x)) :
    ContDiffAt ℝ k (fun z : F × ℝ × ℝ × E =>
      flow (v z.1) z.2.1 z.2.2.1 z.2.2.2) (a, s, t, x) ∧
    ∀ᶠ z : F × ℝ × ℝ × E in 𝓝 (a, s, t, x),
      Flows (v z.1) z.2.1 z.2.2.1 z.2.2.2 := /-impl-/ by
  obtain ⟨hj, he⟩ := joint_flow_param (p := ()) (a := a) (s := s) (t := t) (x := x)
    (v := fun _ => v) hk h (fun r hr => joint_const_param (hv r hr))
  exact ⟨hj.contDiffAt, (continuousAt_const.prodMk continuousAt_id).eventually he⟩

end Param

/-! ### Nonlinear Duhamel -/

/-- Nonlinear Duhamel (Alekseev-Gröbner). Compare against a path y with
equation error e; need existence of the comparison flows throughout. -/
theorem duhamel {y e : ℝ → E}
    (he : ContinuousOn e (uIcc s t))
    (hy : ∀ r ∈ uIcc s t, HasDerivWithinAt y (v r (y r) + e r) (uIcc s t) r)
    (h : ∀ r ∈ uIcc s t, Flows v r t (y r))
    (hv : ∀ r ∈ uIcc s t, ∀ u ∈ uIcc r t, Joint 1 v u (flow v r u (y r))) :
    y t = flow v s t (y s) + ∫ r in s..t, fderiv ℝ (flow v r t) (y r) (e r) := /-impl-/ by
  have hj r hr : Joint 1 (fun u => flow v u t) r (y r) :=
    ((h r hr).joint (hv r hr)).param' (q := r) (g := fun u => (u, t))
      (continuous_id.prodMk continuous_const)
  rw [ftc_uIcc (f := fun u => flow v u t (y u)) ?_ ?_]
  · simp
  · intro r hr
    simpa using (h r hr).deriv_path (hj r hr) (hy r hr)
  · refine (ContinuousOn.clm_apply ?_ he).intervalIntegrable
    intro r hr
    have hc := (hj r hr).continuousAt_fderiv
    have := hc.tendsto.comp (continuousWithinAt_id.prodMk (hy r hr).continuousWithinAt).tendsto
    exact this

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode
