module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.TestSolve
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalCones
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalPull
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Param
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Germ
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJointIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondKernelRelay
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobbyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Door.SecondKernelRoute
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.Ear
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondClearAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.StringClean

/-!
# Short kernel ([V] I)

Goal: for sending & receiving on the same axis, nearby, in non-antipodal
directions, the kernel K extends smoothly through delay zero from the
causal side (`Same.Seed.short`). We'll also give a version with a ball
cutoff (`bound`) and the scaling of retarded readings of tests in general
(`Model.scale`). Those are crucial later on: they'll let us neglect
a small ball around the receiver in the emission identity. See `Emission`.

## Method

Zoom around the receiver by signed scale d (the lens parameter = receiving
port plus d). In these coordinates time is -1 at emission and 0 at reception
when d is the delay. We stay local and work only with tests and fields
near such scales. Our **model** is a parameter-dependent distribution for
representing readings in the zoom coordinates; at d=0 the coefficients are
constant and only the principal part of the wave operator remains.

* First ray geometry under zoom. The metric is composed with the dilation.
  By the ODE, rays from the receiver have the same directions and the event
  is simply the rescaled displacement (`stride`, filled in by line velocity
  at zero). Also survey the `Flat` geometry controlling restriction tests later.
* Define `Model` functional T in a slab at times -2 to 2, using an auxiliary
  wave solver S with smooth dependence on parameters; S is a retarded
  inverse through time 2 on tests. T reads S along the incoming ray.
  Thus we have a transposed system (`Model.string`) and can use the wavefront
  machinery on T. At flat zoom, any characteristic ray can be followed
  to positive time (margin built into slab) where T is zero.
  Thus `Model.front` gives chord constraints on any wavefront there.
* `Model.scale`: test against the real direct listener at positive d.
  A zoom-test solution gives, by undoing zoom, an actual test field on
  which the listener transpose identity specializes to just the
  reading, computable as d times T. Further d² for wave operator; the
  residual is after time 2 so listener doesn't detect it. Thus recover
  T from listener. As distributions: d times the listener field in
  zoom coordinates represents the same distribution as the model
  field (volume scales as d⁴).
* Same-axis taps: take d the delay. Extend K by restriction of model
  to rescaled emitter path and integration, smoothly in parameters.
  Indeed emitter path itself extends smoothly by difference quotients.
  At zero delay the path is a straight null line. By non-antipodality
  on the relevant segment there's no intersection with the incoming ray.
  Hence (`Flat.transverse`) we have wavefront transversality: only a
  cone/chord contribution is possible, and a chord covector doesn't annihilate
  the tangent to the path (it annihilates position, not the timelike
  base point).
  Thus we get `Admissible` in a neighborhood. For short positive delays,
  `Admissible.tap` verifies agreement with the actual signal by scale
  (including wavefront conditions to directly exchange representatives).
  The construction includes trim weights, a compactified family of
  ball cutoffs, possible because the path avoids zero. Parameter u in [0,1],
  full weight at u=0; for positive delay we can cut off within a ball of radius ε
  by taking u = ε/(d+ε).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.Zoom

set_option autoImplicit false

open StableAttractors.Extensions

open Set hiding seq
open _root_.Filter hiding seq
open Topology MeasureTheory Ray Veil ER Weak
open Station.Door
open Station (temporal_clear)
open CAt (thenPost)
open scoped Accelerate

variable {c : Source.Config}

variable {s : Station c} {x : Pt} {q : Port} {t : ℝ}

lemma hit_time (G : Pt → Mat 4) (q : Port) (t : ℝ) : q.hit G t 0 = t := by
  simp [Port.hit, Sky.hit, event]

lemma self (hq : q.1 ∈ s.clear) (hne : q.2 ≠ 0) : Route s q q.time :=
  ⟨hne, Segment.self (Sky.good ((temporal_clear hq).of_le le_top) (ang_mem hne))
    (by rwa [event_aim])⟩

lemma initial (h : Route s q t) :
    HasDerivAt (q.hit s.glass) ((s.glass q.1).skyVec (ang q.2)) q.time :=
  Sky.tangent ((temporal_clear h.start).of_le le_top) (ang_mem h.ne)

/-- Displacement from launch in rescaled coordinates. -/
def stride (s : Station c) (q : Port) (d t : ℝ) : Pt :=
  slopeAt (Function.uncurry (Port.hit s.glass))
    (q, q.time) (0, t) d

variable {d : ℝ}

lemma stride_expand : q.1 + d • stride s q d t = q.hit s.glass (q.time + d*t) := by
  rw [stride, smul_slopeAt]
  simp [hit_self]

lemma strideReg (h : Route s q (q.time + d*t)) : CAt ⊤
    (fun z : (Port × ℝ) × ℝ => stride s z.1.1 z.1.2 z.2) ((q, d), t) := by
  refine contDiffAt_slopeAt ?_ ?_ ?_ ?_ ?_
  · unfold Port.time; fun_prop
  · fun_prop
  · fun_prop
  · simpa using (self h.start h.ne).hitQ.1
  · simpa using h.hitQ.1

lemma stride_zero (h : Route s q q.time) (t) :
    stride s q 0 t = t • (s.glass q.1).skyVec (ang q.2) := by
  have he := (h.hitQ.1.differentiableAt (by simp)).along_right.unique (initial h)
  rw [stride, slopeAt_zero, ← he, ← map_smul]
  simp

/-! ### Incoming ray on zooming -/

abbrev Lens := Port × ℝ

def dest (z : Lens) (x : Pt) := z.1.1 + z.2 • x
def time (z : Lens) (t : ℝ) := z.1.time + z.2 * t
def metric (s : Station c) (z : Lens) := s.glass ∘ dest z
def eye (z : Lens) : Port := (0, z.1.2)

lemma destReg (z : Lens) (x) : CAt ⊤ (fun y : Lens × Pt => dest y.1 y.2) (z, x) := by
  unfold dest CAt; fun_prop

lemma destReg_one (z : Lens) (x) : CAt ⊤ (dest z) x := by unfold dest CAt; fun_prop

lemma dest_deriv (z : Lens) (x) :
    HasFDerivAt (dest z) (z.2 • ContinuousLinearMap.id ℝ Pt) x :=
  ((hasFDerivAt_id x).const_smul z.2).const_add z.1.1

lemma metric_flat (s : Station c) (q : Port) : metric s (q, 0) = fun _ => s.glass q.1 := by
  ext; simp [metric, dest]

lemma time_deriv (z : Lens) (t : ℝ) : HasDerivAt (time z) z.2 t := by
  unfold time
  simpa only [mul_one] using ((hasDerivAt_id' t).const_mul z.2).const_add z.1.time

section

variable (h : Route s q (time (q, d) t))
include h

lemma stride_time : stride s q d t 0 = t := by
  by_cases hd : d = 0
  · subst d; rw [stride_zero (self h.start h.ne)]
    simp [Oriented.skyVec_time (temporal_clear h.start).temporal]
  · have := congrFun (stride_expand (s := s) (q := q) (d := d) (t := t)) 0
    simpa [hit_time, Port.time, hd] using this

lemma strideDeriv {v} (hv : HasDerivAt (q.hit s.glass) v (time (q, d) t)) :
    HasDerivAt (stride s q d) v t := by
  have h₀ := self h.start h.ne
  by_cases hd : d = 0
  · subst d
    simp only [time, zero_mul, add_zero] at hv
    rw [hv.unique (initial h), show stride s q 0 = _ from funext (stride_zero h₀)]
    simpa using (hasDerivAt_id t).smul_const ((s.glass q.1).skyVec (ang q.2))
  · have := ((hv.scomp t (time_deriv _ _)).sub_const q.1).const_smul d⁻¹
    rw [inv_smul_smul₀ hd] at this
    apply this.congr_of_eventuallyEq
    refine Eventually.of_forall fun u => ?_
    rw [Pi.smul_apply, Function.comp_apply, time, ← stride_expand, add_sub_cancel_left,
      inv_smul_smul₀ hd]

end

def pilot (s : Station c) (z : Lens) (t : ℝ) : Phase 3 :=
  (X.tail (stride s z.1 z.2 t), (wing s z.1 (time z t)).2)

section

variable {z : Lens} (h : Route s z.1 (time z t))
include h

lemma loc : event t (pilot s z t) = stride s z.1 z.2 t := by
  simpa only [event, pilot, stride_time h] using (X.cons_tail (stride s z.1 z.2 t))

lemma atPilot : dest z (event t (pilot s z t)) = z.1.hit s.glass (time z t) := by
  rw [loc h]; exact stride_expand

lemma pilotGood : Ray.Good (metric s z) 0 t (pilot s z t) := by
  have ha := temporal_clear h.stop
  rw [← atPilot h] at ha
  have hr : CAt 2 (dest z) (event t (pilot s z t)) := (destReg_one _ _).lower le_top
  refine ⟨⟨thenPost (g := s.glass) (f := dest z) hr (ha.of_le le_top).smooth,
    hr.continuousAt.eventually ha.eventually_temporal⟩,
    contDiffAt_const, ?_⟩
  rw [metric, Function.comp_apply, atPilot h]
  exact h.ok.rad

lemma pilotRhs :
    let b := rhs s.glass 0 (time z t) (wing s z.1 (time z t))
    rhs (metric s z) 0 t (pilot s z t) = (b.1, z.2 • b.2) := by
  have ha := (temporal_clear h.stop).smooth
  rw [← atPilot h] at ha
  have hf := ((ha.differentiableAt (by simp)).hasFDerivAt.comp _ (dest_deriv z _)).fderiv
  dsimp only
  rw [(pilotGood h).rhs_eq, h.ok.rhs_eq, metric, hf, Function.comp_apply, atPilot h]
  rw [show event (time z t) (wing ..) = z.1.hit s.glass (time z t) from rfl]
  apply Prod.ext
  · rfl
  · ext i
    simp only [rhsJet, Pi.zero_apply, pilot, delta, Nat.reduceAdd, fderiv_zero, zero_apply,
      ContinuousLinearMap.comp_smulₛₗ, RingHom.id_apply, ContinuousLinearMap.comp_id,
      smul_apply, Mat.smul_bil, smul_eq_mul, zero_sub, mul_neg, neg_neg, Pi.smul_apply]
    ring

lemma pilotDeriv :
    HasDerivAt (pilot s z) (rhs (metric s z) 0 t (pilot s z t)) t := by
  rw [pilotRhs h]
  have hd := (strideDeriv h h.deriv).xtail
  rw [event, X.tail_cons] at hd
  exact hd.prodMk (h.leg.flows.hasDerivAt.snd_val.scomp _ (time_deriv _ _))

omit h in lemma pilotStart (z : Lens) : pilot s z 0 = Sky.phase (metric s z) 0 (ang z.1.2) := by
  have hs : stride s z.1 z.2 0 = 0 := by simp [stride, slopeAt, Prod.mk_zero_zero]
  simp [pilot, time, wing, Ray.flow_self, Station.aim, Sky.phase, hs, metric, dest]

end

lemma zoomRay {z : Lens} (h : ∀ u ∈ uIcc 0 t, Route s z.1 (time z u)) :
    Flows (metric s z) 0 0 t (Sky.phase (metric s z) 0 (ang z.1.2)) ∧
    (eye z).hit (metric s z) t = stride s z.1 z.2 t ∧
    (eye z).l (metric s z) t = z.1.l s.glass (time z t) := by
  have hp : Sol (metric s z) 0 (pilot s z) (uIcc 0 t) :=
    ⟨fun u hu => pilotGood (h u hu), fun u hu => (pilotDeriv (h u hu)).hasDerivWithinAt⟩
  have ht := h t right_mem_uIcc
  have e : Sky.ride (metric s z) (eye z).1 (ang (eye z).2) t = pilot s z t := by
    have := hp.flow_eq
    rw [pilotStart z] at this; exact this
  refine ⟨by rw [← pilotStart z]; exact hp.flows,
    by rw [Port.hit, Sky.hit, e, loc ht], ?_⟩
  simp only [Port.l, Port.q, Sky.q, Port.hit, Sky.hit, e]
  rw [show metric s z (event t (pilot s z t)) = s.glass (z.1.hit s.glass (time z t)) by
    rw [metric, Function.comp_apply, atPilot ht]]
  rfl

/-! ### Flat geometry -/

namespace Flat

variable {g : Mat 4} (hg : Temporal g)
include hg

def vector (g : Mat 4) (p : X 3) : Pt := clock g 0 p • vel g 0 p

lemma light {p} (hp : p ≠ 0) :
    Lightlike g dtCov (vector g p) :=
  (lightlike_vel hg hp).smul (clock_pos hg ((radicand_zero_pos hg).mpr hp))

lemma time {p} (hp : p ≠ 0) : vector g p 0 = 1 := by
  have hv := vel_pos hg ((radicand_zero_pos hg).mpr hp)
  rw [vector, Pi.smul_apply, smul_eq_mul, clock_eq hg, inv_mul_cancel₀ hv.ne']

lemma bound : ∃ B, ∀ p, p ≠ 0 → ‖vector g p‖ ≤ B := by
  obtain ⟨C, -, hC⟩ := hg.norm_le
  refine ⟨C, fun p hp => ?_⟩
  simpa [time hg hp] using hC.self_of_nhds _ (light hg hp).future

lemma flatGood {z : Phase 3} (hne : z.2 ≠ 0) (t : ℝ) :
    Ray.Good (fun _ => g) 0 t z :=
  ⟨⟨contDiffAt_const, Eventually.of_forall fun _ => hg⟩, contDiffAt_const,
    (radicand_zero_pos hg).mpr hne⟩

lemma flatFlow {z : Phase 3} (hne : z.2 ≠ 0) (s t) :
    Flows (fun _ => g) 0 s t z ∧
    event t (flow (fun _ => g) 0 s t z) = event s z + (t-s) • vector g z.2 := by
  let v := speed g 0 z.2
  let u := fun t => (z.1 + (t-s) • v, z.2)
  have hs : Sol (fun _ => g) 0 u (uIcc s t) := by
    have hb (τ) : Ray.Good (fun _ => g) 0 τ (u τ) := flatGood hg (z := u τ) hne _
    refine ⟨fun τ _ => hb τ, fun τ _ => HasDerivAt.hasDerivWithinAt ?_⟩
    have he : rhs (fun _ => g) 0 τ (u τ) = (v, 0) := by
      rw [(hb τ).rhs_eq]; simp [rhsJet, delta, v, u]; rfl
    rw [he]
    apply HasDerivAt.prodMk _ (hasDerivAt_const _ _)
    simpa only [one_smul] using (((hasDerivAt_id' τ).sub_const s).smul_const v).const_add z.1
  have hu : u s = z := by simp [u]
  refine ⟨by rw [← hu]; exact hs.flows, ?_⟩
  have hf := hs.flow_eq
  rw [hu] at hf; rw [hf]
  apply X.ext_tail
  · simp [event, time hg hne]
  · simp [event, u, v, vector, speed]

lemma straight {p : Port} (hne : p.2 ≠ 0) (hp : p.1 = 0) (t) :
    p.hit (fun _ => g) t = t • g.skyVec (ang p.2) := by
  rw [Port.hit, Sky.hit, Sky.ride, (flatFlow hg _ _ t).2, Sky.event_phase, hp,
    hg.skyVec_eq (ang_mem hne)]
  · simp [Sky.phase, vector]
  · exact hg.skyMom_ne (ne_zero_of_mem_shell (ang_mem hne))

variable {D : Set Pt} {ξ : Pt}

lemma chordAway (hq : q.1 = 0) (h : chord (fun _ => g) D q x ξ) (hξ : ξ ≠ 0) :
    x 0 < 0 ∧ g.bil x x = 0 ∧ ξ ⬝ᵥ x = 0 ∧
    ∀ a, Timelike g dtCov a → ξ ⬝ᵥ a ≠ 0 := by
  obtain ⟨ht, z, hx, hs, he, r, rfl⟩ := h
  have hn := hs.flows.start.snd_ne
  rw [(flatFlow hg hn ..).2, hx, Port.time, hq] at he
  simp only [Pi.zero_apply, zero_sub, neg_smul, ← sub_eq_add_neg, sub_eq_zero] at he
  rw [Port.time, hq] at ht
  have hu := lightlike_vel hg hn
  have null : g.bil (vel g 0 z.2) (vel g 0 z.2) = 0 := hu.1
  refine ⟨ht, ?_, ?_, fun a ha => ?_⟩
  · rw [he]; simp [vector, null]
  · rw [he, smul_dotProduct, vector, ← mv_vel hg, dotProduct_comm, ← Mat.bil_eq_dot]; simp [null]
  · rw [smul_dotProduct, ← mv_vel hg, dotProduct_comm, ← Mat.bil_eq_dot]
    exact mul_ne_zero (left_ne_zero_of_smul hξ) (hg.bil_neg ha hu.future hu.ne).ne

lemma null (hq : q.1 = 0) (hne : q.2 ≠ 0)
    (h : ChordFront (fun _ => g) D q x ξ) (hξ : ξ ≠ 0) :
    g.bil x x = 0 := by
  rcases h with rfl | ⟨_, he, _⟩ | h
  · simp [hq]
  · rw [← he, straight hg hne hq]; simp [(hg.skyVec_lightlike (ang_mem hne)).1]
  · exact (chordAway hg hq h hξ).2.1

def span (g : Mat 4) (p : X 3) (t : ℝ) : Pt :=
  -X.cons 1 (-g.shift) + (t+1) • g.skyVec p

/-- The two straight lines miss. -/
lemma miss {p r : X 3} (hp : p ∈ shell 3) (hr : r ∈ shell 3) (hne : p ≠ -r)
    (ht : t ∈ Icc (-1 : ℝ) 0) :
    span g p t ≠ t • g.skyVec r := by
  intro he
  unfold span Mat.skyVec at he
  rw [← hg.skyFrame_normal, ← Mat.mv_neg, ← Mat.mv_smul, ← Mat.mv_smul,
    ← Mat.mv_add] at he
  have he' := congrArg X.tail (Mat.mv_injective hg.skyFrame_det.ne' he)
  have hd : X.tail (dtCov : Pt) = 0 := by ext; simp [dtCov, X.tail]
  rw [X.tail_add, X.tail_neg, hd, neg_zero, zero_add, X.tail_smul, X.tail_smul,
    X.tail_cons, X.tail_cons] at he'
  have hv := congrArg len he'
  rw [len_smul, len_smul, show len p = 1 from hp, show len r = 1 from hr,
    abs_of_nonneg (by linarith only [ht.1] : 0 ≤ t+1), abs_of_nonpos ht.2] at hv
  rw [mul_one, mul_one] at hv
  refine hne (smul_right_injective _ (by linarith only [hv] : t+1 ≠ 0) ?_)
  dsimp only
  rw [he', hv, neg_smul, smul_neg, neg_neg]

lemma transverse {p : X 3} (hp : p ∈ shell 3) (hq : q.1 = 0) (hne : q.2 ≠ 0)
    (hd : p ≠ -ang q.2) (ht : t ∈ Icc (-1 : ℝ) 1)
    (ha : Timelike g dtCov (X.cons 1 (-g.shift)))
    (h : ChordFront (fun _ => g) D q (span g p t) ξ) (hξ : ξ ≠ 0) :
    t ∈ Ioo (-1 : ℝ) 1 ∧ ξ ⬝ᵥ g.skyVec p ≠ 0 := by
  have he : span g p t 0 = t := by simp [span, hg.skyVec_time]
  rcases h with hz | ⟨hn, hz, _⟩ | h
  · rw [hq] at hz
    rw [hz] at he
    have ht' : t = 0 := he.symm
    exact (miss hg hp (ang_mem hne) hd ⟨ht.1, ht'.le⟩ (by rw [hz, ht', zero_smul])).elim
  · rw [he, Port.time, hq] at hn
    rw [he, straight hg hne hq] at hz
    exact (miss hg hp (ang_mem hne) hd ⟨ht.1, hn.le⟩ hz.symm).elim
  · obtain ⟨hn, -, heq, hν⟩ := chordAway hg hq h hξ
    rw [he] at hn
    rw [span, dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul] at heq
    have hn₀ := hν _ ha
    refine ⟨⟨lt_of_le_of_ne ht.1 ?_, hn.trans zero_lt_one⟩, ?_⟩
    · rintro rfl; exact hn₀ (by linarith only [heq])
    · intro h0; rw [h0] at heq; exact hn₀ (by linarith only [heq])

end Flat

/-! ### Local model -/

open Wave.Energy.TestSolve

def op (s : Station c) (z : Lens) : Wave.LinearEq IdS :=
  fun x =>
    let a := s.strings (dest z x)
    (a.p, fun k => (if k.isSome then z.2 else z.2^2) • a.low k)

def slab (b : ℝ) : Set Pt := {x | |x 0| < 2 ∧ ‖x‖ < b}

lemma slab_open (b) : IsOpen (slab b) := by
  change IsOpen ({x : Pt | |x 0| < 2} ∩ {x | ‖x‖ < b})
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt continuous_norm continuous_const)

lemma slab_bdd (b) : Bornology.IsBounded (slab b) :=
  Metric.isBounded_ball (x := (0 : Pt)) (r := b) |>.subset
    fun _ hx => by simpa using hx.2

variable {R b : ℝ} {z : Lens}

lemma op_reg (hs : s.Relay R) (hx : dest z x ∈ s.clear) :
    CAt ⊤ (Function.uncurry (op s)) (z, x) := by
  have h := thenPost (destReg z x) (hs.coeff _ hx)
  refine h.fst.prodMk (contDiffAt_pi.mpr fun k => ?_)
  have hk := contDiffAt_pi.mp h.snd k
  by_cases hc : k.isSome <;>
    simp only [hc, ↓reduceIte]
  · exact contDiffAt_fst.snd.smul hk
  · exact (contDiffAt_fst.snd.pow 2).smul hk

lemma op_good (hs : s.Relay R) (hx : dest z x ∈ s.clear) :
    (op s z x).p.Good := by
  change (s.strings _).p.Good
  rw [hs.prin hx]; exact (temporal_clear hx).temporal.wpOf_good

/-- Solve on a slightly bigger slab and a slightly bigger parameter
set. Large spatial margins will allow propagation at the flat lens.
The actual analytic arguments are restricted to `U`. -/
structure Model (s : Station c) (R : ℝ) (q : Port) (b : ℝ) where
  B : ℝ
  K : Set Pt
  U : Set Lens
  V : Set Lens
  S : Lens → TenF → TenF
  relay : s.Relay R
  pos : 0 < B
  margin : b ≤ B
  width {p} : p ≠ 0 → b + 4 * ‖Flat.vector (s.glass q.1) p‖ < B
  openU : IsOpen U
  base : (q, 0) ∈ U
  range : U ⊆ V
  solve : Wave.Energy.TestSolve.Valid (op s) 2 (slab B) K V S
  inlet {z : _} : z ∈ U → s.Inlet R z.1
  clear {z : Lens} {x : _} : z ∈ U → x ∈ slab B ∪ K → dest z x ∈ s.clear
  tube {z : Lens} {x : _} : z ∈ U → x ∈ K → dest z x ∈ Cyl.tube R
  flight {z : Lens} {t : _} : z ∈ U → t ∈ Icc (-2) 0 → Route s z.1 (time z t)
  stride_bd {z : Lens} {t : _} : z ∈ U → t ∈ Icc (-2) 0 → ‖stride s z.1 z.2 t‖ < B

lemma continuous_rad : Continuous Cyl.rad := by unfold Cyl.rad; fun_prop

lemma model_exists [c.Ready] (hs : s.Good) (hl : s.Lobby R) (hi : s.Inlet R q)
    (b : ℝ) : Nonempty (Model s R q b) := by
  have hr := hs.relay hl
  have hq := hl.clear hs (show q.1 ∈ Cyl.tube R from hi.rad.le)
  have hg := (temporal_clear hq).temporal
  let z : Lens := (q, 0)
  have he (x) : dest z x = q.1 := by simp [dest, z]
  have hn (x) : ∀ᶠ p : Lens × Pt in 𝓝 (z, x), dest p.1 p.2 ∈ Cyl.tube R := by
    filter_upwards [(destReg z x).continuousAt.eventually (continuous_rad.continuousAt.eventually
      (gt_mem_nhds (by rw [he]; exact hi.rad : Cyl.rad (dest z x) < R)))] with p hp using hp.le
  obtain ⟨C, hC⟩ := Flat.bound hg
  obtain ⟨B, hB⟩ := exists_gt (|b| + 4 * |C|)
  have ho (x) : (op s z x).p = Wave.wpOf (s.glass q.1) := by
    change (s.strings _).p = _
    rw [he]; exact hr.prin hq
  obtain ⟨K, V, S, hK, -, hoV, hV, hsol⟩ := solve hg.wpOf_good ho
    (fun x => (hn x).mono fun p hp =>
      ⟨op_reg hr (hl.clear hs hp), (op_good hr (hl.clear hs hp)).1⟩)
    (slab_bdd B) (T := 2) (fun x hx => (le_abs_self _).trans hx.1.le)
  have hm : ∀ᶠ u in 𝓝 z, ∀ t ∈ Icc (-2) 0,
      Route s u.1 (time u t) ∧ ‖stride s u.1 u.2 t‖ < B := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hf : Route s z.1 (time z t) := by
      simpa [time, z] using self hq hi.ne
    have hc : ContinuousAt (fun p : Lens × ℝ => (p.1.1, time p.1 p.2)) (z, t) := by
      unfold time Port.time; fun_prop
    have hc' := (strideReg hf).continuousAt.norm
    refine (hc.eventually hf.near).and (hc'.eventually (gt_mem_nhds ?_))
    change ‖stride s q 0 t‖ < B
    rw [stride_zero (self hq hi.ne), hg.skyVec_eq (ang_mem hi.ne), norm_smul]
    have hb := hC _ (hg.skyMom_ne (ne_zero_of_mem_shell (ang_mem hi.ne)))
    exact lt_of_le_of_lt
      (mul_le_mul (by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨ht.1, ht.2.trans (by norm_num)⟩ :
          ‖t‖ ≤ 2)
        (hb.trans (le_abs_self _)) (norm_nonneg _) (by norm_num))
      (by linarith only [abs_nonneg C, abs_nonneg b, hB])
  have hn' : ∀ᶠ u in 𝓝 z, ∀ x ∈ closure (slab B) ∪ K, dest u x ∈ Cyl.tube R :=
    ((slab_bdd B).isCompact_closure.union hK).eventually_forall_of_forall_eventually
      (fun x _ => hn x)
  have hi' : ∀ᶠ u in 𝓝 z, s.Inlet R u.1 :=
    continuousAt_fst.eventually (hl.inlet_near hs hi)
  obtain ⟨U, hU, hoU, hUz⟩ := mem_nhds_iff.mp
    ((hm.and hn').and (hi'.and (eventually_mem_set.mpr (hoV.mem_nhds hV))))
  exact ⟨{
    B := B
    K := K
    U := U
    V := V
    S := S
    relay := hr
    pos := lt_of_le_of_lt (by positivity) hB
    margin := (le_abs_self b).trans ((le_add_of_nonneg_right (by positivity)).trans hB.le)
    width := fun {p} hp => by linarith only [hC p hp, le_abs_self b, le_abs_self C, hB]
    openU := hoU
    base := hUz
    range := fun _ hu => (hU hu).2.2
    solve := hsol
    inlet hu := (hU hu).2.1
    clear hu hx := hl.clear hs ((hU hu).1.2 _ (hx.imp_left (fun h => subset_closure h)))
    tube hu hx := (hU hu).1.2 _ (.inr hx)
    flight hu ht := ((hU hu).1.1 _ ht).1
    stride_bd hu ht := ((hU hu).1.1 _ ht).2
  }⟩

namespace Model

variable (m : Model s R q b)

abbrev D := slab m.B

def weight (s : Station c) (z : Lens) (t : ℝ) :=
  ear (z.1.l s.glass (time z t))

def hear (s : Station c) (z : Lens) (u : TenF) (t : ℝ) : ℝ :=
  weight s z t (u (stride s z.1 z.2 t))

def T (z : Lens) (φ : TenF) : ℝ :=
  ∫ t in (-2 : ℝ)..0, hear s z (m.S z φ) t

def rep := packReg m.D (fun _ : Unit => m.T)
def field (z : Lens) : 𝒲 TenF := fun x => m.rep () (z, x)

lemma weightReg (hz : z ∈ m.U) (ht : t ∈ Icc (-2) 0) :
    CAt ⊤ (fun p : Lens × ℝ => weight s p.1 p.2) (z, t) := by
  have hc : CAt ⊤ (fun p : Lens × ℝ => (p.1.1, time p.1 p.2)) (z, t) := by
    unfold CAt time Port.time; fun_prop
  have hf := m.flight hz ht
  exact thenPost (thenPost hc hf.l_reg) (ear_reg hf.l_pos.ne')

variable {φ ψ : TenF}

lemma hearReg (hz : z ∈ m.U) (ht : t ∈ Icc (-2) 0) (hφ : Test m.D φ) :
    CAt ⊤ (fun p : Lens × ℝ => hear s p.1 (m.S p.1 φ) p.2) (z, t) := by
  have hc := thenPost (contDiffAt_fst.prodMk (strideReg (m.flight hz ht)))
    (m.solve.smooth hφ).contDiffAt
  exact (m.weightReg hz ht).clm_apply hc

lemma hearInt (hz : z ∈ m.U) (hφ : Test m.D φ) :
    IntervalIntegrable (hear s z (m.S z φ)) volume (-2) 0 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le (by norm_num)]
  intro t ht
  exact ((m.hearReg hz ht hφ).continuousAt.comp (f := fun t => (z, t))
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

lemma smooth (hφ : Test m.D φ) :
    COn ⊤ (fun z => m.T z φ) m.U := by
  intro z hz
  refine contDiffAt_intervalIntegral (f := fun t z => hear s z (m.S z φ) t) fun t ht => ?_
  rw [uIcc_of_le (by norm_num)] at ht
  apply joint_of_contDiffAt
  exact thenPost (contDiffAt_snd.prodMk contDiffAt_fst) (x := (t, z)) (m.hearReg hz ht hφ)

lemma linear (hz : z ∈ m.U) : TestLinear m.D (m.T z) where
  add hφ hψ := by
    unfold T
    rw [m.solve.add hφ hψ, ← intervalIntegral.integral_add (m.hearInt hz hφ) (m.hearInt hz hψ)]
    simp [hear]
  smul hφ r := by
    unfold T
    rw [m.solve.smul hφ]
    simp [hear, intervalIntegral.integral_const_mul]

lemma bound {K : Set Lens} (hK : IsCompact K) (hU : K ⊆ m.U) :
    Equibounded m.D (fun z : K => m.T z) := by
  have hc : ContinuousOn (fun p : Lens × ℝ => weight s p.1 p.2) (K ×ˢ Icc (-2) 0) :=
    fun _ hp => (m.weightReg (hU hp.1) hp.2).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hc
  obtain ⟨n, B, hB, hb⟩ := m.solve.bound
  refine ⟨n, (|C|+1)*B*2, by positivity, fun φ hφ r hr z => ?_⟩
  rw [show _ * r = (|C|+1) * (B*r) * |(0 : ℝ) - -2| by norm_num; ring]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le (by norm_num)]
  intro t ht
  unfold hear
  refine ((weight s z t).le_opNorm _).trans (mul_le_mul ?_
    (hb hφ hr z (m.range (hU z.property)) _) (norm_nonneg _) (by positivity))
  exact (hC (z, t) ⟨z.property, Ioc_subset_Icc_self ht⟩).trans (by linarith only [le_abs_self C])

lemma action : ParamAction m.U m.D (fun _ : Unit => m.T) where
  action _ _ hz := {
    toTestLinear := m.linear hz
    bd _ hs := by
      obtain ⟨n, C, hC, hb⟩ := m.bound isCompact_singleton (singleton_subset_iff.mpr hz)
      exact ⟨n, C, hC, fun _ h _ hr _ => hb (h.mono hs) hr ⟨_, rfl⟩⟩
  }
  uniform hφ := uniform_fixed (m.smooth hφ)

lemma clearD (hz : z ∈ m.U) (hx : x ∈ m.D) : dest z x ∈ s.clear :=
  m.clear hz (.inl hx)

lemma all (hz : z ∈ m.U) (ht : t ∈ Icc (-2) 0) :
    ∀ u ∈ uIcc 0 t, Route s z.1 (time z u) := by
  rw [uIcc_of_ge ht.2]; exact fun _ hu => m.flight hz ⟨ht.1.trans hu.1, hu.2⟩

lemma string : Strung (Ioo (-2) 2) m.U m.D (metric s) eye m.T (op s) 0 where
  p_open := m.openU
  x_open := slab_open m.B
  t_open := isOpen_Ioo
  time _ hx := abs_lt.mp hx.1
  metric := fun _ hx => thenPost (destReg _ _) (temporal_clear (m.clearD hx.1 hx.2)).smooth
  temporal := fun _ hz _ hx => (temporal_clear (m.clearD hz hx)).temporal
  port := fun _ _ => contDiffAt_const.prodMk contDiffAt_fst.snd
  vertex _ hz := ⟨show (0 : Pt) ∈ m.D from ⟨by simp, by simpa using m.pos⟩, (m.inlet hz).ne⟩
  ray z hz t ht hn := by
    have hi : t ∈ Icc (-2) 0 := ⟨ht.1.le, hn⟩
    refine ⟨(zoomRay (m.all hz hi)).1, fun u hu => ?_⟩
    change (eye z).hit (metric s z) u ∈ m.D
    replace hu : u ∈ Icc t 0 := by rwa [uIcc_of_ge hn] at hu
    have hu' : u ∈ Icc (-2) 0 := ⟨ht.1.le.trans hu.1, hu.2⟩
    rw [(zoomRay (m.all hz hu')).2.1]
    exact ⟨by rw [stride_time (m.flight hz hu')]
              exact abs_lt.mpr ⟨ht.1.trans_le hu.1, hu.2.trans_lt (by norm_num)⟩,
      m.stride_bd hz hu'⟩
  coeff := fun _ hx => op_reg m.relay (m.clearD hx.1 hx.2)
  prin _ hz _ hx := m.relay.prin (m.clearD hz hx)
  rest := fun _ _ => contDiffAt_const
  action := m.action
  eqn z hz φ hφ := by
    have hs : m.S z (wave (op s z) φ) = φ := m.solve.left hφ (m.range hz)
    rw [show Ioo (-2) 2 ∩ Iic (eye z).time = Ioc (-2) 0 by
      ext t
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_lt (by norm_num)⟩, h.2⟩⟩]
    simp only [Pi.zero_apply, zero_dotProduct, integral_zero, add_zero]
    rw [T, hs, intervalIntegral.integral_of_le (by norm_num)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have hr := zoomRay (m.all hz (Ioc_subset_Icc_self ht))
    rw [rate_eq, hr.2.1, hr.2.2]; rfl

lemma pw (hz : z ∈ m.U) (hx : x ∈ m.D) : PWAt m.rep z x :=
  pw_packReg m.action m.openU (slab_open _) z hz x hx

lemma tends (hz : z ∈ m.U) (hφ : Test m.D φ) :
    Tendsto (seq (∫ x, m.field z x ⬝ᵥ φ x)) atTop (𝓝 (m.T z φ)) :=
  tends_packReg m.action m.openU (slab_open _) () hz hφ

lemma late (hz : z ∈ m.U) (hx : x ∈ m.D) (ht : 0 < x 0) :
    ∀ ξ, ¬PWF m.rep z x ξ := by
  have hn : {y : Pt | 0 < y 0} ∈ 𝓝 x :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds ht
  refine no_pwf_packReg m.openU (slab_open _) m.action hz hx
    (inter_mem hn ((slab_open _).mem_nhds hx)) ?_
  filter_upwards [m.openU.mem_nhds hz] with z' hz' a φ hφ
  unfold T
  refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans (by simp)
  change ∀ x ∈ uIcc _ _, _
  rw [uIcc_of_le (by norm_num)]
  intro t ht
  rw [hear, m.solve.ret (hφ.mono inter_subset_right), map_zero]
  intro y hy
  rw [stride_time (m.flight hz' ht)] at hy
  by_contra hne
  exact (hy.trans ht.2).not_gt (hφ.mem hne).1

lemma slab (hx : x ∈ Zoom.slab b) : x ∈ m.D := ⟨hx.1, hx.2.trans_le m.margin⟩

include m in lemma flat : Temporal (s.glass q.1) :=
  (temporal_clear (m.flight m.base (t := 0) (by constructor <;> norm_num)).start).temporal

/-- Wavefront constraint for the model at scale zero. -/
lemma front {ξ} (hx : x ∈ Zoom.slab b) (hw : PWF m.rep (q, 0) x ξ) :
    ChordFront (fun _ => s.glass q.1) m.D (eye (q, 0)) x ξ := by
  rw [← metric_flat]
  apply m.string.front m.base (m.slab hx) hw
  rw [metric_flat]
  intro z hz _ hn
  have ht := abs_lt.mp hx.1
  obtain ⟨t, ht₁, ht₂⟩ := exists_between (max_lt ht.2 (by norm_num : (0 : ℝ) < 2))
  obtain ⟨htx, ht₀⟩ := max_lt_iff.mp ht₁
  have hs : Segment (fun _ => s.glass q.1) (x 0) t z m.D := by
    refine ⟨(Flat.flatFlow m.flat hn _ _).1, ?_⟩
    rw [uIcc_of_le htx.le]
    intro u hu
    constructor
    · simpa [event] using abs_lt.mpr ⟨ht.1.trans_le hu.1, hu.2.trans_lt ht₂⟩
    · rw [(Flat.flatFlow m.flat hn ..).2, hz]
      apply (norm_add_le ..).trans_lt
      rw [norm_smul]
      refine lt_trans (add_lt_add_of_lt_of_le hx.2
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) (m.width hn)
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith only [ht₂, hu.1, hu.2, ht.1]
  exact ⟨t, htx.le, hs, m.late m.base hs.mem (by simpa [event]) _⟩

end Model

/-! ### Identifying test actions -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma pd_dest (z : Lens) (i : Fin 4) (u : Pt → E)
    (hu : Differentiable ℝ u) :
    pd i (u ∘ dest z) = z.2 • (pd i u ∘ dest z) := by
  ext x
  have he := ((hu (dest z x)).hasFDerivAt.comp x (dest_deriv z x)).fderiv
  simp [pd, he]

lemma pd_scale (d : ℝ) (u : Pt → E) (i : Fin 4) :
    pd i (d • u) = d • pd i u := by
  ext; simp [pd, fderiv_const_smul_field]

lemma wave_dest (s : Station c) (z : Lens) {u : TenF}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (x : Pt) :
    wave (op s z) (u ∘ dest z) x = z.2^2 • wave s.strings u (dest z x) := by
  have h₁ := fun i => pd_dest z i u (hu.differentiable (by simp))
  have h₂ (i j) : pd i (pd j (u ∘ dest z)) x = z.2^2 • pd i (pd j u) (dest z x) := by
    rw [h₁, pd_scale, pd_dest]
    · simp [smul_smul, sq]
    · intro y
      exact (CAt.pd hu.contDiffAt j (l := 1) le_top).differentiableAt (by simp)
  unfold wave Wave.Coeff.acc Wave.Coeff.vel Wave.WP.vel
  rw [smul_sub, smul_add, smul_add]
  simp only [pds_cons, pds_nil, h₂, Finset.smul_sum]
  have hp : (op s z x).p = (s.strings (dest z x)).p := rfl
  rw [hp]
  simp only [smul_comm _ (z.2^2), sub_right_inj, add_right_inj]
  funext i
  simp only [Pi.smul_apply, Wave.Coeff.lower, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  cases k with
  | none => simp [op, Wave.Coeff.low, Wave.jet, mul_assoc]
  | some k =>
    cases k using Fin.cases <;> simp [op, Wave.Coeff.low, Wave.jet, h₁] <;> ring

def back (z : Lens) (x : Pt) := z.2⁻¹ • (x - z.1.1)

lemma back_dest (hd : 0 < z.2) (x) : back z (dest z x) = x := by
  simp [back, dest, inv_smul_smul₀ hd.ne']

lemma dest_back (hd : 0 < z.2) (x) : dest z (back z x) = x := by
  simp [back, dest, smul_inv_smul₀ hd.ne']

lemma back_le (hd : 0 < z.2) (h : x 0 ≤ time z t) : back z x 0 ≤ t :=
  (inv_mul_le_iff₀ hd).mpr (sub_le_iff_le_add'.mpr h)

lemma backTest {D S : Set Pt} (hd : 0 < z.2) (h : MapsTo (dest z) D S)
    {φ : Pt → E} (hφ : Test D φ) : Test S (φ ∘ back z) := by
  apply Test.of_supp (hφ.smooth.comp (by unfold back; fun_prop))
    (hφ.compact.image (f := dest z) (by unfold dest; fun_prop))
    (Set.image_subset_iff.mpr (fun _ hx => h (hφ.supp hx)))
  intro x hx
  exact ⟨_, subset_tsupport _ hx, dest_back hd x⟩

lemma compact_uniform {A I : Type} [TopologicalSpace A] {K : Set A} {l : Filter I}
    {P : A → I → Prop} (hK : IsCompact K)
    (h : ∀ x ∈ K, ∀ᶠ p in 𝓝 x ×ˢ l, P p.1 p.2) :
    ∀ᶠ i in l, ∀ x ∈ K, P x i := by
  have u : ∀ᶠ p in 𝓝ˢ K ×ˢ l, P p.1 p.2 := hK.mem_nhdsSet_prod_of_forall h
  exact ((tendsto_snd.prodMk tendsto_fst).eventually u).curry.mono fun _ h => h.self_of_nhdsSet

lemma late_read (hs : s.Relay R) (hi : s.Inlet R q)
    {φ : TenF} (hφ : Test s.clear φ)
    (ht : ∀ x ∈ tsupport φ, q.time < x 0) :
    s.direct.read q φ = 0 := by
  have ha : s.direct.Allowed R q := fun _ => hi
  refine tendsto_nhds_unique (hs.tends ha hφ) (tendsto_const_nhds.congr' ?_)
  have he : ∀ᶠ n in atTop, ∀ x ∈ tsupport φ, seq (s.direct.field q x) n = 0 :=
    compact_uniform hφ.compact (fun x hx => hs.zero ha (hφ.supp hx) (.inr ⟨rfl, ht x hx⟩))
  filter_upwards [he] with n hn
  have he' (x) : seq (s.direct.field q x) n ⬝ᵥ φ x = 0 := by
    by_cases hx : φ x = 0
    · simp [hx]
    · rw [hn x (subset_tsupport _ hx), zero_dotProduct]
  change 0 = ∫ x, seq (s.direct.field q x) n ⬝ᵥ φ x
  simp [he']

namespace Model

variable (m : Model s R q b) {φ : TenF}

lemma sound (hd : 0 < z.2) (hφ : Test m.D φ) :
    reading s.glass (m.S z φ ∘ back z) z.1 = z.2 * m.T z φ := by
  let f := Kernel.rate s.glass (m.S z φ ∘ back z) z.1
  change ∫ t in Iic z.1.time, f t = _
  calc
    _ = ∫ t in Ioc (time z (-2)) z.1.time, f t := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic (fun _ ht => ht.2)
      rintro t ⟨ht, h⟩
      have he : t ≤ time z (-2) := le_of_not_gt (fun he => h ⟨he, ht⟩)
      rw [show f t = _ from rate_eq .., Function.comp_apply, m.solve.ret hφ, map_zero]
      intro y hy
      by_contra hne
      have hi := (abs_lt.mp (hφ.mem hne).1).1
      exact (hi.trans_le hy).not_ge (back_le hd (by rwa [hit_time]))
    _ = z.2 • ∫ t in (-2 : ℝ)..0, f (time z t) := by
      unfold time
      rw [intervalIntegral.smul_integral_comp_add_mul, mul_zero, add_zero,
        intervalIntegral.integral_of_le (by linarith only [hd])]
    _ = _ := by
      rw [smul_eq_mul, T]
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      have he : dest z (stride s z.1 z.2 t) = z.1.hit s.glass (time z t) :=
        stride_expand
      dsimp only
      rw [show f _ = _ from rate_eq .., Function.comp_apply, ← he, back_dest hd]
      rfl

/-- Reading of a forcing supported in the zoom slab, via T. -/
lemma scale (hz : z ∈ m.U) (hd : 0 < z.2) (hφ : Test m.D φ) :
    s.direct.read z.1 (φ ∘ back z) = z.2^3 * m.T z φ := by
  let u := m.S z φ ∘ back z
  let v := wave s.strings u
  have hk := m.solve.test hφ z
  have hu : Test s.clear u := backTest hd (fun _ hx => m.clear hz (.inr hx)) hk
  have hv := m.relay.wave_test hu
  have hψ := backTest hd (fun _ hx => m.clearD hz hx) hφ
  have ha : s.direct.Allowed R z.1 := fun _ => m.inlet hz
  have hl := (m.relay.action.action () ha).toTestLinear
  have he : s.direct.read z.1 v = z.2 * m.T z φ := by
    obtain ⟨f, _, hf⟩ := m.relay.transpose s.direct
    have hi (x) : f z.1 x ⬝ᵥ u x = 0 := by
      by_cases h : u x = 0
      · rw [h, dotProduct_zero]
      · rw [(hf _ ha).1, zero_dotProduct]
        rw [← dest_back hd x]
        exact m.tube hz (hk.mem h)
    rw [show v = _ from rfl, (hf _ ha).2 _ hu]
    simp only [hi, integral_zero, add_zero]; exact m.sound hd hφ
  have hdif : s.direct.read z.1 (φ ∘ back z - z.2^2 • v) = 0 := by
    apply late_read m.relay (m.inlet hz) (hψ.sub (hv.const_smul _))
    -- Difference supported after zoom time 2.
    have sub : tsupport (φ ∘ back z - z.2^2 • v) ⊆ {x | time z 2 ≤ x 0} := by
      apply closure_minimal _ (isClosed_le continuous_const (by fun_prop))
      intro x hx
      change time z 2 ≤ x 0
      by_contra! ht
      apply hx
      rw [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, sub_eq_zero]
      have hi := wave_dest s z hu.smooth (back z x)
      have hux : u ∘ dest z = m.S z φ := by ext; simp [u, back_dest hd]
      rw [dest_back hd, hux] at hi
      refine Eq.trans ?_ hi
      symm; apply m.solve.right hφ (m.range hz)
      exact back_le hd ht.le
    exact fun x hx => lt_of_lt_of_le (by unfold time; linarith only [hd]) (sub hx)
  rw [hl.sub hψ (hv.const_smul _), hl.smul hv, he, smul_eq_mul, sub_eq_zero] at hdif
  rw [hdif]; ring

end Model

lemma dest_tr (z : Lens) (x ξ) :
    Axes.tr (fderiv ℝ (dest z) x) ξ = z.2 • ξ := by
  rw [(dest_deriv ..).fderiv, ← Axes.trL_apply, map_smul]
  simp [Axes.trL_apply]

/-- Station voice pulled to the lens. -/
def revoice (s : Station c) (z : Lens) : 𝒲 TenF :=
  fun x => z.2 • s.direct.field z.1 (dest z x)

namespace Model

variable (m : Model s R q b) {φ : TenF}

lemma revoice_front (hz : z ∈ m.U) (hd : 0 < z.2) (hx : x ∈ m.D)
    {η} (hw : WF (revoice s z) x η) :
    ∃ ξ, PWF s.direct.family z.1 (dest z x) ξ ∧ η = z.2 • ξ := by
  have hp := m.relay.pw (m := s.direct) _ (fun _ => m.inlet hz) _ (m.clearD hz hx)
  have ha := hp.slice ()
  have hr : ∀ᶠ y in 𝓝 x, CAt ⊤ (dest z) y := Eventually.of_forall (destReg_one z)
  let u : 𝒲 TenF := s.direct.field z.1
  have ht (ξ) (h : WF u (dest z x) ξ) :
      Axes.tr (fderiv ℝ (dest z) x) ξ ≠ 0 := by
    rw [dest_tr]; exact smul_ne_zero hd.ne' h.ne_zero
  have hb := ha.pull hr ht
  have h : WF (fun y => u (dest z y)) x η :=
    Front.of_smul (b := fun _ => z.2) hw hb.dummy (Eventually.of_forall fun _ => contDiffAt_const)
  obtain ⟨ξ, hξ, rfl⟩ := WF.of_pull h ha hr ht
  exact ⟨ξ, Front.of_slice (a := ()) hξ hp, dest_tr ..⟩

lemma revoice_limit (hz : z ∈ m.U) (hd : 0 < z.2) (hφ : Test m.D φ) :
    Tendsto (seq (∫ x, revoice s z x ⬝ᵥ φ x)) atTop (𝓝 (m.T z φ)) := by
  let F : 𝒲 (Pt → ℝ) := fun x => s.direct.field z.1 x ⬝ᵥ φ (back z x)
  have hψ := backTest hd (fun _ hx => m.clearD hz hx) hφ
  have h : Tendsto (seq (∫ x, F x)) atTop (𝓝 (s.direct.read z.1 (φ ∘ back z))) :=
    m.relay.tends (fun _ => m.inlet hz) hψ
  rw [m.scale hz hd hφ] at h
  replace h := h.const_mul (z.2 * (z.2^4)⁻¹)
  rw [show z.2 * (z.2^4)⁻¹ * (z.2^3 * m.T z φ) = m.T z φ by field_simp] at h
  apply h.congr
  intro n
  let : Tick := ⟨n⟩
  have hm := Measure.integral_comp_smul_of_nonneg volume (fun y => F (z.1.1 + y)) z.2
    (hR := hd.le)
  rw [(measurePreserving_add_left volume z.1.1).integral_comp
    (Homeomorph.addLeft z.1.1).measurableEmbedding F,
     show Module.finrank ℝ Pt = 4 by simp, smul_eq_mul] at hm
  change _ * ∫ x, F x = ∫ x, revoice s z x ⬝ᵥ φ x
  rw [mul_assoc, ← hm, ← integral_const_mul]
  simp [F, show ∀ a, z.1.1 + z.2 • a = dest z a from fun _ => rfl, back_dest hd, revoice]

/-- Validity and component values for any realization of the packed functional. -/
private lemma realizes (v : 𝒲 TenF) (hv : ∀ [Tick], COn ⊤ v m.D)
    (ht : ∀ φ, Test m.D φ →
      Tendsto (seq (∫ x, v x ⬝ᵥ φ x)) atTop (𝓝 (m.T z φ))) :
    Weak.Valid m.D v ∧ ∀ f, Test m.D f →
      pair v f = fun i => m.T z (fun x => f x • Pi.single i 1) := by
  have hp (f) (hf : Test m.D f) :
      Tendsto (seq (probe v f)) atTop
        (𝓝 (fun i => m.T z (fun x => f x • Pi.single i 1))) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    apply (ht _ (hf.smul_right (fun _ _ => contDiffAt_const))).congr
    intro n
    let : Tick := ⟨n⟩
    have he := (ContinuousLinearMap.proj i : Ten ℝ →L[ℝ] ℝ).integral_comp_comm
      (hf.smul_right hv).integrable
    change (∫ x, v x ⬝ᵥ (f x • Pi.single i 1)) = probe v f i
    simpa [probe] using he
  exact ⟨⟨hv, fun hf => converges_of_tendsto (hp _ hf)⟩, fun _ hf => wlim_eq (hp _ hf)⟩

lemma revoice_eq (hz : z ∈ m.U) (hd : 0 < z.2) (hx : x ∈ m.D) :
    WEq (revoice s z) (m.field z) x := by
  have hf : ∀ [Tick], COn ⊤ (m.field z) m.D :=
    by intro _ y hy; exact ((m.pw hz hy).slice ()).smooth
  have hv : ∀ [Tick], COn ⊤ (revoice s z) m.D := by
    intro _ y hy
    have hp := m.relay.pw (m := s.direct) _ (fun _ => m.inlet hz) _ (m.clearD hz hy)
    have := thenPost (destReg_one z y) (hp.slice ()).smooth
    exact (contDiffAt_const (c := z.2)).smul this
  obtain ⟨hf', he⟩ := m.realizes _ hf (fun _ => m.tends hz)
  obtain ⟨hv', he'⟩ := m.realizes _ hv (fun _ => m.revoice_limit hz hd)
  have hn := (slab_open _).mem_nhds hx
  exact ⟨hv'.wAt hn, hf'.wAt hn, m.D, hn, fun f h => (he' _ h).trans (he _ h).symm⟩

end Model

/-! ### Same-axis taps -/

namespace Same

abbrev Pair := Pt × Pt
def emit (a : Axis) (r : Pair) := Port.onAxis a r.1
def recv (a : Axis) (r : Pair) := Port.onAxis a r.2
def delay (r : Pair) := r.2 0 - r.1 0
def lenz (a : Axis) (r : Pair) : Lens := (recv a r, delay r)
def slope (a : Axis) (r : Pair) := slopeAt a.pos (r.1 0) 1 (delay r)

/-- Emitting ray in receiver zoom coordinates. -/
def path (s : Station c) (a : Axis) (r : Pair) (t : ℝ) :=
  -slope a r + stride s (emit a r) (delay r) (t+1)

def tangent (s : Station c) (a : Axis) (r : Pair) (t : ℝ) :=
  let l := (emit a r).l s.glass (time (lenz a r) t)
  (l 0)⁻¹ • l

variable {a : Axis} {o r : Pair} {T : ℝ}

lemma slope_eq (a : Axis) (r : Pair) :
    delay r • slope a r = (recv a r).1 - (emit a r).1 := by
  rw [slope, smul_slopeAt, smul_eq_mul, mul_one, delay, add_sub_cancel]
  rfl

lemma t_eq : time (lenz a r) t = (emit a r).time + delay r * (t+1) := by
  simp [time, lenz, recv, emit, Port.onAxis, Port.time, Axis.pos_time, delay]; ring

lemma path_eq :
    dest (lenz a r) (path s a r t) =
      (emit a r).hit s.glass (time (lenz a r) t) := by
  change (recv a r).1 + delay r • _ = _
  rw [t_eq, path, smul_add, smul_neg, slope_eq, ← stride_expand]
  abel

lemma path_deriv (h : Route s (emit a r) (time (lenz a r) t)) :
    HasDerivAt (path s a r) (tangent s a r t) t := by
  simp only [tangent]
  rw [t_eq] at h ⊢
  apply HasDerivAt.const_add
  have hd := strideDeriv (d := delay r) (t := t+1) h h.deriv_l
  have := hd.scomp t ((hasDerivAt_id' t).add_const 1)
  rw [one_smul] at this; exact this

lemma delayReg (r : Pair) : CAt ⊤ delay r := by unfold CAt delay; fun_prop

structure Regular (s : Station c) (a : Axis) (r : Pair) : Prop where
  e : a.GoodAt s.glass (r.1 0)
  rcv : a.GoodAt s.glass (r.2 0)

namespace Regular

variable (h : Regular s a r)
include h

lemma near : ∀ᶠ z in 𝓝 r, Regular s a z := by
  have h₁ : ContinuousAt (fun z : Pair => z.1 0) r := by fun_prop
  have h₂ : ContinuousAt (fun z : Pair => z.2 0) r := by fun_prop
  filter_upwards [h₁.eventually h.e.near, h₂.eventually h.rcv.near] with _ using Regular.mk

omit h in lemma axisReg (hx : a.GoodAt s.glass (x 0)) : CAt ⊤ (Port.onAxis a) x :=
  (thenPost (x := x) (contDiffAt_apply ..) hx.pos_reg).prodMk (by fun_prop)

lemma emitReg : CAt ⊤ (emit a) r := thenPost contDiffAt_fst (axisReg h.e)
lemma recvReg : CAt ⊤ (recv a) r := thenPost contDiffAt_snd (axisReg h.rcv)

lemma lensReg : CAt ⊤ (lenz a) r := h.recvReg.prodMk (delayReg _)

lemma slopeReg : CAt ⊤ (slope a) r := by
  refine contDiffAt_slopeAt (by fun_prop) contDiffAt_const (delayReg _) ?_ ?_
  · simpa using h.e.pos_reg
  · simpa [delay] using h.rcv.pos_reg

lemma wtReg : CAt ⊤ (fun p : Pair × ℝ => (emit a p.1, time (lenz a p.1) p.2)) (r, t) := by
  have he := thenPost (x := (r, t)) contDiffAt_fst h.emitReg
  have hl := thenPost (x := (r, t)) contDiffAt_fst h.lensReg
  unfold time Port.time
  exact he.prodMk ((contDiffAt_pi.mp hl.fst.fst 0).add (hl.snd.mul contDiffAt_snd))

lemma pathReg (hf : Route s (emit a r) (time (lenz a r) t)) :
    CAt ⊤ (Function.uncurry (path s a)) (r, t) := by
  rw [t_eq] at hf
  have he := thenPost (x := (r, t)) contDiffAt_fst h.slopeReg
  have hi := thenPost (x := (r, t)) contDiffAt_fst (h.emitReg.prodMk (delayReg _))
  have := thenPost (hi.prodMk (contDiffAt_snd.add contDiffAt_const)) (strideReg hf)
  exact he.neg.add this

lemma tangentReg (hf : Route s (emit a r) (time (lenz a r) t)) :
    CAt ⊤ (Function.uncurry (tangent s a)) (r, t) := by
  have hl := thenPost h.wtReg hf.l_reg
  exact ((contDiffAt_pi.mp hl 0).inv hf.l_pos.ne').smul hl

lemma strideReg (hf : Route s (recv a r) (time (lenz a r) t)) :
    CAt ⊤ (fun p : Pair × ℝ => stride s (recv a p.1) (delay p.1) p.2) (r, t) := by
  have hl := thenPost (x := (r, t)) contDiffAt_fst h.lensReg
  exact thenPost (hl.prodMk contDiffAt_snd) (Zoom.strideReg (d := delay r) (t := t) hf)

end Regular

/-- Base case (delay zero) to deform from. -/
structure Seed (s : Station c) (R : ℝ) (a : Axis) (o : Pair) : Prop where
  good : s.Good
  lobby : s.Lobby R
  timeEq : o.1 0 = o.2 0
  axis : a.GoodAt s.glass (o.1 0)
  angle : ang (emit a o).2 ≠ -ang (recv a o).2
  outlet : s.Outlet R (emit a o)
  inlet : s.Inlet R (recv a o)

namespace Seed

variable (h : Seed s R a o)
include h

lemma reg : Regular s a o := ⟨h.axis, h.timeEq ▸ h.axis⟩
lemma zero : delay o = 0 := sub_eq_zero.mpr h.timeEq.symm

lemma same : (emit a o).1 = (recv a o).1 := congrArg a.pos h.timeEq

lemma slopeBase : slope a o = deriv a.pos (o.1 0) := by
  rw [slope, h.zero, slopeAt_zero]; rfl

lemma timelike : Timelike (s.glass (recv a o).1) dtCov (slope a o) := by
  rw [h.slopeBase, ← h.same]; exact h.axis.timelike

lemma slope_shift : slope a o = X.cons 1 (-(s.glass (recv a o).1).shift) := by
  rw [h.slopeBase, ← h.same]; exact h.axis.vel.deriv

lemma temp : Temporal (s.glass (recv a o).1) := h.reg.rcv.at_pos.temporal

lemma atZero (t) : time (lenz a o) t = (emit a o).time := by
  rw [t_eq, h.zero, zero_mul, add_zero]

variable [c.Ready]

lemma outlet_near : ∀ᶠ r in 𝓝 o, s.Outlet R (emit a r) :=
  h.reg.emitReg.continuousAt.eventually (h.lobby.outlet_near h.good h.outlet)

lemma inlet_near : ∀ᶠ r in 𝓝 o, s.Inlet R (recv a r) :=
  h.reg.recvReg.continuousAt.eventually (h.lobby.inlet_near h.good h.inlet)

lemma relay : s.Relay R := h.good.relay h.lobby

lemma launch : Route s (emit a o) (emit a o).time :=
  self (h.lobby.clear h.good h.outlet.rad.le) h.outlet.ne

lemma here (t) : Route s (emit a o) (time (lenz a o) t) := by
  rw [h.atZero]; exact h.launch

lemma flyNear (t) : ∀ᶠ p in 𝓝 (o, t), Route s (emit a p.1) (time (lenz a p.1) p.2) :=
  h.reg.wtReg.continuousAt.eventually (h.here t).near

lemma pathBase (t) :
    path s a o t = Flat.span (s.glass (recv a o).1) (ang (emit a o).2) t := by
  rw [path, h.slope_shift, h.zero, stride_zero h.launch, h.same]; rfl

lemma tangentBase (t) :
    tangent s a o t = (s.glass (recv a o).1).skyVec (ang (emit a o).2) := by
  simp only [tangent, h.atZero, ← h.same]
  exact h.launch.deriv_l.unique (initial h.launch)

lemma miss {t} (ht : t ∈ Icc (-1 : ℝ) 0) :
    path s a o t ≠ t • (s.glass (recv a o).1).skyVec (ang (recv a o).2) := by
  rw [h.pathBase]
  exact Flat.miss h.temp (ang_mem h.outlet.ne) (ang_mem h.inlet.ne) h.angle ht

lemma path_ne (t) : path s a o t ≠ 0 := by
  intro he
  have : t = 0 := by
    have := congrFun he 0
    simpa [h.pathBase, Flat.span, h.temp.skyVec_time] using this
  subst t
  apply h.miss (t := 0) (by constructor <;> norm_num)
  rwa [zero_smul]

lemma separate : ∀ᶠ r in 𝓝 o, ∀ t ∈ Icc (-1 : ℝ) 0,
    path s a r t ≠ stride s (recv a r) (delay r) t := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
  have hf := self (h.lobby.clear h.good h.inlet.rad.le) h.inlet.ne
  have hc := h.reg.strideReg (t := t) (by simpa [time, lenz, h.zero] using hf)
  refine ((h.reg.pathReg (h.here t)).continuousAt.prodMk hc.continuousAt).eventually
    ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds ?_)
  change path _ _ _ _ ≠ stride _ _ _ _
  rw [h.zero, stride_zero hf]
  exact h.miss ht

lemma noContact : ∀ᶠ r in 𝓝 o, 0 < delay r → ¬ s.Contact (emit a r) (recv a r) := by
  filter_upwards [h.outlet_near, h.inlet_near, h.separate] with r hp hq hsep hd hc
  obtain ⟨t, ht, -, he⟩ :=
    (h.lobby.contact_iff h.good hp.rad.le hp.ne hq.rad.le hq.ne).mp hc
  have hex : ∃ u ∈ Icc (-1 : ℝ) 0, time (lenz a r) u = t := by
    refine intermediate_value_Icc (f := time (lenz a r)) (by norm_num) ?_ ?_
    · unfold time; fun_prop
    · rw [t_eq]
      simpa [time, lenz] using ht
  obtain ⟨u, hu, rfl⟩ := hex
  apply hsep u hu
  rw [← path_eq, time, lenz, ← stride_expand] at he
  exact smul_right_injective _ hd.ne' (add_left_cancel he)

lemma ch : ∀ᶠ r in 𝓝 o, 0 < delay r →
    Cyl.Ch (s.G .inner) (emit a r).1 (recv a r).1 := by
  let pos (p : Pair × ℝ) := (emit a p.1).1 + p.2 • ((recv a p.1).1 - (emit a p.1).1)
  have he : ∀ᶠ r in 𝓝 o, ∀ t ∈ Icc (0 : ℝ) 1,
      Timelike (s.G .inner (pos (r, t))) dtCov (slope a r) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have e : pos (o, t) = (recv a o).1 := by simp [pos, h.same]
    have hp : CAt ⊤ pos (o, t) := by
      have hf := thenPost (x := (o, t)) contDiffAt_fst h.reg.emitReg
      have hg := thenPost (x := (o, t)) contDiffAt_fst h.reg.recvReg
      exact hf.fst.add (contDiffAt_snd.smul (hg.fst.sub hf.fst))
    have hs := thenPost (x := (o, t)) contDiffAt_fst h.reg.slopeReg
    have ht := h.reg.rcv.at_pos
    change TemporalAt _ _ (recv a o).1 at ht
    rw [← e] at ht
    have c := ((thenPost hp ht.smooth).prodMk ((CAt.const (dtCov : Pt)).prodMk hs)).continuousAt
    have hm := h.timelike
    rw [← e] at hm
    have heq := h.lobby.glass_germ h.good h.inlet.rad.le
    rw [← e] at heq
    filter_upwards [hp.continuousAt.eventually heq, c.eventually hm.eventually] with z hz h
    change Timelike (s.G .inner (pos z)) _ _
    rw [← hz]; exact h
  have hR : R ≤ 1 := by linarith only [h.lobby.small]
  filter_upwards [h.outlet_near, h.inlet_near, he] with r hp hq he hd
  exact Relation.TransGen.single ⟨hp.rad.le.trans hR, hq.rad.le.trans hR,
    fun t ht => by simpa only [slope_eq] using (he t ht).smul hd⟩

end Seed

/-- Shape used to remove a small spacetime ball. -/
structure Shape where
  val : Pt → ℝ
  reg : COn ⊤ val univ
  outer (x : Pt) : 1 ≤ ‖x‖ → val x = 1

def trim (χ : Shape) (u : ℝ) (x : Pt) :=
  if u = 0 then 1 else χ.val (((1-u)/u) • x)

lemma trimReg (χ : Shape) (u : ℝ) (hx : x ≠ 0) :
    CAt ⊤ (Function.uncurry (trim χ)) (u, x) := by
  by_cases hu : u = 0
  · subst u
    have hn : ContinuousAt (fun p : ℝ × Pt => |1-p.1| * ‖p.2‖ - |p.1|) (0, x) := by fun_prop
    apply contDiffAt_const (c := (1 : ℝ)) |>.congr_of_eventuallyEq
    filter_upwards [hn.eventually (lt_mem_nhds (a := 0) (by simpa using hx))] with p hp
    by_cases h : p.1 = 0
    · exact ite_eq_left h
    change trim χ p.1 p.2 = 1
    rw [trim, ite_eq_right h]
    apply χ.outer
    rw [norm_smul, Real.norm_eq_abs, abs_div, div_mul_eq_mul_div, le_div_iff₀ (abs_pos.mpr h)]
    simpa using (sub_pos.mp hp).le
  · have hi : CAt ⊤ (fun p : ℝ × Pt => ((1-p.1) / p.1) • p.2) (u, x) := by
      unfold CAt; fun_prop (disch := exact hu)
    exact (thenPost hi (χ.reg _ trivial)).congr_of_eventuallyEq
      ((continuousAt_fst.eventually_ne hu).mono fun _ hn => ite_eq_right hn)

def sample (s : Station c) (a : Axis) (χ : Shape) (p : (Pair × ℝ) × ℝ) : Ten ℝ :=
  trim χ p.1.2 (path s a p.1.1 p.2) • s.beam (emit a p.1.1) (time (lenz a p.1.1) p.2)

abbrev period := Icc (-1 : ℝ) 1

variable {m : Model s R (recv a o) b}

abbrev Cross (m : Model s R (recv a o) b) (z : Lens) (x : Pt) (t : ℝ) (v : Pt) :=
  ∀ ξ, PWF m.rep z x ξ → t ∈ Ioo (-1) 1 ∧ ξ ⬝ᵥ v ≠ 0

-- Persistence of the transverse test: reduce to compact sphere of covectors.

lemma Cross.near {v : Pt} (h : Cross m z x t v) (hp : PWAt m.rep z x) :
    ∀ᶠ p in 𝓝 ((z, x), t, v), Cross m p.1.1 p.1.2 p.2.1 p.2.2 := by
  have he : ∀ᶠ p in 𝓝 ((z, x), t, v), ∀ ξ ∈ shell 4,
      PWF m.rep p.1.1 p.1.2 ξ → p.2.1 ∈ Ioo (-1) 1 ∧ ξ ⬝ᵥ p.2.2 ≠ 0 := by
    refine (isCompact_shell 4).eventually_forall_of_forall_eventually fun ξ hξ => ?_
    have c : Continuous (fun p : ((Lens × Pt) × ℝ × Pt) × Pt =>
        (p.1.2.1, p.2 ⬝ᵥ p.1.2.2)) := by unfold dotProduct; fun_prop
    by_cases hw : PWF m.rep z x ξ
    · obtain ⟨ht, hv⟩ := h ξ hw
      exact ((c.continuousAt (x := (((z, x), t, v), ξ))).eventually
        (prod_mem_nhds (isOpen_Ioo.mem_nhds ht) (isOpen_ne.mem_nhds hv))).mono fun _ ha _ => ha
    · exact ((continuousAt_fst.fst.fst.prodMk (continuousAt_fst.fst.snd.prodMk
        continuousAt_snd)).eventually (not_front_near hw
        (ne_zero_of_mem_shell hξ))).mono fun _ ha hf => (ha hf).elim
  filter_upwards [he, continuousAt_fst.eventually hp.near] with p he hp ξ hξ
  have hn := inv_ne_zero (len_ne_zero.mpr hξ.ne_zero)
  obtain ⟨ht, hν⟩ := he _ (ang_mem hξ.ne_zero) ((front_smul_iff hp hn).mpr hξ)
  refine ⟨ht, fun he => hν ?_⟩
  rw [ang, smul_dotProduct, he, smul_zero]

structure Leg (m : Model s R (recv a o) b) (r : Pair) (t : ℝ) : Prop where
  flight : Route s (emit a r) (time (lenz a r) t)
  loc : path s a r t ∈ m.D
  miss : path s a r t ≠ 0
  transverse : Cross m (lenz a r) (path s a r t) t (tangent s a r t)
  beam : ∀ᶠ z in 𝓝 (emit a r, time (lenz a r) t), CAt ⊤ (Function.uncurry s.beam) z

structure Admissible (m : Model s R (recv a o) b) (T : ℝ) (r : Pair) : Prop where
  reg : Regular s a r
  lens : lenz a r ∈ m.U
  outlet : s.Outlet R (emit a r)
  exit : s.Exit (emit a r) T
  time : time (lenz a r) 1 < T
  leg (t : ℝ) : t ∈ period → Leg m r t
  clear : 0 < delay r → s.direct.Clear (emit a r) (recv a r)
  separated : 0 < delay r → ¬ s.Contact (emit a r) (recv a r)

namespace Seed

variable [c.Ready] (h : Seed s R a o)
include h

omit [c.Ready] in lemma lensEq : lenz a o = (recv a o, 0) := by rw [lenz, h.zero]

lemma stable
    (ht : t ∈ period) (hx : path s a o t ∈ slab b) :
    ∀ᶠ z in 𝓝 (o, t),
      Cross m (lenz a z.1) (path s a z.1 z.2) z.2 (tangent s a z.1 z.2) := by
  have h₁ := thenPost (x := (o, t)) contDiffAt_fst h.reg.lensReg
  have h₂ := h.reg.pathReg (h.here t)
  have h₃ := h.reg.tangentReg (h.here t)
  have hr : Cross m (lenz a o) (path s a o t) t (tangent s a o t) := by
    rw [h.lensEq]
    intro ξ hw
    have hf := m.front hx hw
    rw [h.pathBase] at hf
    have hm := h.timelike
    rw [h.slope_shift] at hm
    rw [h.tangentBase]
    exact Flat.transverse (q := eye (recv a o, 0)) h.temp (ang_mem h.outlet.ne)
      rfl h.inlet.ne h.angle ht hm hf hw.ne_zero
  refine ((h₁.prodMk h₂).prodMk (contDiffAt_snd.prodMk h₃)).continuousAt.eventually
    (hr.near (m.pw (h.lensEq ▸ m.base) (m.slab hx)))

lemma near (hT : s.Exit (emit a o) T) :
    ∃ (b : ℝ) (m : Model s R (recv a o) b), ∀ᶠ r in 𝓝 o, Admissible m T r := by
  have hc : ContinuousOn (path s a o) period := by
    intro t _
    have := thenPost (x := t) (contDiffAt_const (c := o) |>.prodMk contDiffAt_id)
      (h.reg.pathReg (h.here t))
    exact this.continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hx (t) (ht : t ∈ period) : path s a o t ∈ slab (C+1) := by
    refine ⟨?_, (hC _ ht).trans_lt (lt_add_one _)⟩
    have he : path s a o t 0 = t := by simp [h.pathBase, Flat.span, h.temp.skyVec_time]
    rw [he]; exact abs_lt.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  obtain ⟨m⟩ := model_exists h.good h.lobby h.inlet (C+1)
  have ht : ∀ᶠ r in 𝓝 o, time (lenz a r) 1 < T := by
    have hc := thenPost (x := o) (contDiffAt_id.prodMk contDiffAt_const) (h.reg.wtReg (t := 1))
    exact hc.snd.continuousAt.eventually (gt_mem_nhds ((h.atZero _).trans_lt hT.2.1))
  have he : ∀ᶠ r in 𝓝 o, ∀ t ∈ period, Leg m r t := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hc := (h.reg.pathReg (h.here t)).continuousAt
    have w := (h.relay.beamOpen hT _ (show time (lenz a o) t ∈ _ by
      rw [h.atZero]; exact ⟨le_rfl, hT.2.1.le⟩)).eventually_nhds
    filter_upwards [h.flyNear t,
      hc.eventually ((slab_open _).mem_nhds (m.slab (hx t ht))),
      hc.eventually_ne (h.path_ne t), h.stable ht (hx t ht),
      h.reg.wtReg.continuousAt.eventually w] with p using Leg.mk
  refine ⟨_, m, ?_⟩
  filter_upwards [he, h.reg.near, h.reg.lensReg.continuousAt.eventually
    (m.openU.mem_nhds (h.lensEq ▸ m.base)), h.outlet_near,
    h.reg.emitReg.continuousAt.eventually (h.relay.exit_near hT), ht,
    h.ch, h.noContact] with r he hr hm ho hx ht hc hn
  exact ⟨hr, hm, ho, hx, ht, he, fun hd _ => .inl (hc hd), hn⟩

end Seed

/-- Through-zero continuation, using model voice. -/
def extension (m : Model s R (recv a o) b) (χ : Shape) (z : Pair × ℝ) :=
  wlim (∫ t in period, m.field (lenz a z.1) (path s a z.1 t) ⬝ᵥ sample s a χ (z, t))

namespace Admissible

variable (h : Admissible m T r)
include h

lemma probe (χ : Shape) (u : ℝ) :
    Probe m.rep (fun z : Pair × ℝ => lenz a z.1)
      (fun p => path s a p.1.1 p.2) (sample s a χ) (fun _ => -1) (fun _ => 1) (r, u) := by
  let π := fun p : (Pair × ℝ) × ℝ => (p.1.1, p.2)
  have reg (p) : CAt ⊤ π p := contDiffAt_fst.fst.prodMk contDiffAt_snd
  let P := fun p : (Pair × ℝ) × ℝ => path s a p.1.1 p.2
  have he (t) (ht : t ∈ period) : ∀ᶠ p in 𝓝 ((r, u), t),
      CAt ⊤ P p ∧ CAt ⊤ (sample s a χ) p := by
    have hw := (thenPost (reg ((r, u), t)) h.reg.wtReg).continuousAt
    have hp := (thenPost (reg ((r, u), t)) (h.reg.pathReg ((h.leg t ht).flight))).continuousAt
    filter_upwards [continuousAt_fst.fst.eventually h.reg.near,
      hw.eventually ((h.leg t ht).flight).near, hw.eventually ((h.leg t ht).beam),
      hp.eventually_ne ((h.leg t ht).miss)] with p hr hf hb hn
    have hw := thenPost (thenPost (reg p) hr.wtReg) hb
    have hp := thenPost (reg p) (hr.pathReg hf)
    have hc := thenPost (contDiffAt_fst.snd.prodMk hp) (trimReg χ _ hn)
    exact ⟨hp, hc.smul hw⟩
  exact {
    span := by norm_num
    left := Eventually.of_forall fun _ => contDiffAt_const
    right := Eventually.of_forall fun _ => contDiffAt_const
    param := by
      filter_upwards [continuousAt_fst.eventually h.reg.near] with p hr
      exact thenPost (x := p) contDiffAt_fst hr.lensReg
    path := fun t ht => (he t ht).mono fun _ => And.left
    weight := fun t ht => (he t ht).mono fun _ => And.right
    valid := fun t ht => m.pw h.lens ((h.leg t ht).loc)
    transverse := fun t ht _ => by
      dsimp only
      rw [(path_deriv ((h.leg t ht).flight)).deriv]
      exact (h.leg t ht).transverse
  }

lemma smooth (χ : Shape) (u : ℝ) : CAt ⊤ (extension m χ) (r, u) := by
  obtain ⟨_, hn, hs⟩ := (h.probe χ u).regular.limit
  exact hs.smooth () _ (mem_of_mem_nhds hn)

lemma allowed : s.direct.Allowed R (recv a r) :=
  fun _ => m.inlet h.lens

variable (hd : 0 < delay r)

include hd
lemma trans_revoice (ht : t ∈ period) {η}
    (hw : WF (revoice s (lenz a r)) (path s a r t) η) :
    t ∈ Ioo (-1) 1 ∧ η ⬝ᵥ tangent s a r t ≠ 0 := by
  obtain ⟨ξ, hξ, rfl⟩ := m.revoice_front h.lens hd ((h.leg t ht).loc) hw
  change PWF s.direct.family (recv a r) _ ξ at hξ
  have hf := (h.leg t ht).flight
  rw [path_eq] at hξ
  refine ⟨⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, ?_⟩
  · rintro rfl
    rw [t_eq, neg_add_cancel, mul_zero, add_zero, hit_self] at hξ
    exact m.relay.start h.allowed h.outlet (h.clear hd) ξ hξ
  · rintro rfl
    have ht : (recv a r).time < ((emit a r).hit s.glass (Zoom.time (lenz a r) 1)) 0 := by
      simpa [hit_time, Zoom.time, lenz] using hd
    rcases m.relay.front (h.allowed rfl) hf.stop hξ with he | he | he
    · rw [he] at ht; exact lt_irrefl _ ht
    · exact ht.not_gt he.1
    · exact ht.not_gt he.1
  · have ht' : Zoom.time (lenz a r) t ∈ Icc (emit a r).time T := by
      refine ⟨?_, le_trans ?_ h.time.le⟩
      · rw [t_eq]; exact le_add_of_nonneg_right (mul_nonneg hd.le (by linarith only [ht.1]))
      · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.2 hd.le)
    simp only [smul_dotProduct, tangent, dotProduct_smul, smul_eq_mul]
    refine mul_ne_zero (inv_ne_zero hf.l_pos.ne') (mul_ne_zero hd.ne' ?_)
    intro he
    exact h.separated hd (m.relay.obstruction h.allowed h.outlet (h.clear hd)
      h.exit _ ht' _ hξ he).2.2.1

-- Exchange distribution representatives under restriction.

private lemma switch (χ : Shape) (u : ℝ) :
    wlim (∫ t in period,
      revoice s (lenz a r) (path s a r t) ⬝ᵥ sample s a χ ((r, u), t)) =
    extension m χ (r, u) := by
  have hp := h.probe χ u
  refine probe_congr (x := path s a r)
    (h := fun t => sample s a χ ((r, u), t)) hp.span ?_ ?_
    (fun t ht => m.revoice_eq h.lens hd ((h.leg t ht).loc)) ?_
  · intro t ht
    exact ((continuousAt_const.prodMk continuousAt_id).eventually (hp.path t ht)).mono
      fun z hz => thenPost (x := z) ((contDiffAt_const (c := (r, u))).prodMk contDiffAt_id) hz
  · intro t ht
    exact ((continuousAt_const.prodMk continuousAt_id).eventually (hp.weight t ht)).mono
      fun z hz => thenPost (x := z) ((contDiffAt_const (c := (r, u))).prodMk contDiffAt_id) hz
  · intro t ht _ ξ hw
    rw [(path_deriv ((h.leg t ht).flight)).deriv]
    rcases hw with hw|hw
    · exact h.trans_revoice hd ht hw
    · exact (h.leg t ht).transverse _ (Front.of_slice (a := ()) hw (m.pw h.lens ((h.leg t ht).loc)))

theorem tap (χ : Shape) (u : ℝ) {w : ℝ → ℝ}
    (hw : ∀ t ∈ period, w (Zoom.time (lenz a r) t) = trim χ u (path s a r t)) :
    wlim (s.tap (s.direct.field (recv a r)) (emit a r) T w) =
      extension m χ (r, u) := by
  rw [← h.switch hd]
  have hstart : Zoom.time (lenz a r) (-1) = (emit a r).time := by rw [t_eq]; ring
  have hend : (emit a r).time ≤ Zoom.time (lenz a r) 1 := by rw [t_eq]; linarith only [hd]
  have hz : ∀ᶠ n in atTop, ∀ t ∈ Icc (Zoom.time (lenz a r) 1) T,
      seq (s.direct.field (recv a r) ((emit a r).hit s.glass t)) n = 0 := by
    refine compact_uniform isCompact_Icc fun t ht => ?_
    have hf : Route s (emit a r) t :=
      ⟨h.exit.1, h.exit.2.2.1.mono (Icc_subset_uIcc ⟨hend.trans ht.1, ht.2⟩)⟩
    have hi : (recv a r).time < (emit a r).hit s.glass t 0 := by
      rw [hit_time]
      exact lt_of_lt_of_le (by simpa [Zoom.time, lenz] using hd) ht.1
    have hc := thenPost (x := t) ((contDiffAt_const (c := emit a r)).prodMk contDiffAt_id) hf.hitQ.1
    exact (hc.continuousAt.tendsto.prodMap tendsto_id).eventually
      (m.relay.zero h.allowed hf.stop (.inr ⟨rfl, hi⟩))
  unfold wlim limUnder
  apply congrArg lim
  apply Filter.map_congr
  filter_upwards [hz] with n hn
  let : Tick := ⟨n⟩
  let f t := w t * (s.direct.field (recv a r) ((emit a r).hit s.glass t) ⬝ᵥ s.beam (emit a r) t)
  change (∫ t in Icc _ T, f t) = ∫ t in period, revoice s _ _ ⬝ᵥ sample _ _ _ _
  calc
    _ = ∫ t in Icc (emit a r).time (Zoom.time (lenz a r) 1), f t := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
        (Icc_subset_Icc le_rfl h.time.le) ?_
      rintro t ⟨ht, hne⟩
      have he : s.direct.field (recv a r) ((emit a r).hit s.glass t) = 0 :=
        hn t ⟨le_of_not_gt (fun he => hne ⟨ht.1, he.le⟩), ht.2⟩
      simp [f, he]
    _ = (lenz a r).2 • ∫ t in period, f (Zoom.time (lenz a r) t) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hend]
      rw [← hstart, period, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact (intervalIntegral.smul_integral_comp_add_mul ..).symm
    _ = _ := by
      rw [← integral_smul]
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      simp only [revoice, sample, path_eq, f, hw t ht, dotProduct_smul,
        smul_dotProduct, smul_eq_mul]
      rw [mul_left_comm]; rfl

lemma full (χ : Shape) :
    s.K (emit a r) (recv a r) = extension m χ (r, 0) := by
  have ht := h.tap hd χ 0 (w := 1) (fun t _ => by simp [trim])
  rwa [m.relay.tap_kernel h.allowed h.outlet (h.clear hd) h.exit
    (fun _ => h.separated hd)] at ht

end Admissible

def cutWeight (s : Station c) (χ : Shape) (q p : Port) (ε t : ℝ) :=
  χ.val (ε⁻¹ • (p.hit s.glass t - q.1))

lemma Admissible.cut (h : Admissible m T r) (hd : 0 < delay r)
    (χ : Shape) {ε : ℝ} (hε : 0 < ε) :
    wlim (s.tap (s.direct.field (recv a r)) (emit a r) T
      (cutWeight s χ (recv a r) (emit a r) ε)) =
    extension m χ (r, ε/(delay r + ε)) := by
  apply h.tap hd
  intro t ht
  rw [trim, ite_eq_right (by positivity), cutWeight, ← path_eq]
  change χ.val (ε⁻¹ • (((recv a r).1 + delay r • _) - _)) = _
  rw [add_sub_cancel_left, smul_smul]
  congr 2
  field_simp
  ring

lemma Seed.bound [c.Ready] (h : Seed s R a o)
    (hT : s.Exit (emit a o) T) (χ : Shape) :
    ∃ C, ∀ᶠ r in 𝓝 o, 0 < delay r → ∀ ε, 0 < ε →
      |wlim (s.tap (s.direct.field (recv a r)) (emit a r) T
        (cutWeight s χ (recv a r) (emit a r) ε))| ≤ C := by
  obtain ⟨b, m, hm⟩ := h.near hT
  obtain ⟨D, hK, hD, hsub⟩ :=
    exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hm)
  have hs {z} (hz : z ∈ D) : Admissible m _ z := interior_subset (hsub hz)
  have hc : ContinuousOn (extension m χ) (D ×ˢ Icc 0 1) := by
    rintro ⟨r, u⟩ ⟨hr, _⟩
    exact ((hs hr).smooth χ u).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨C, ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hD] with r hr hd ε hε
  rw [(hs hr).cut hd _ hε]
  exact hC _ ⟨hr, by positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_left hd.le)⟩

lemma Seed.short [c.Ready] (h : Seed s R a o) :
    ∃ f : Pair → ℝ, ∀ᶠ z in 𝓝 o, CAt ⊤ f z ∧
      (z.1 0 < z.2 0 → s.K (emit a z) (recv a z) = f z) := by
  obtain ⟨b, m, hm⟩ := h.near (h.relay.finish h.outlet)
  let χ : Shape := ⟨fun _ => 1, fun _ _ => contDiffAt_const, fun _ _ => rfl⟩
  refine ⟨fun z => extension m χ (z, 0), ?_⟩
  filter_upwards [hm] with z hz
  have := thenPost (x := z) (contDiffAt_id.prodMk contDiffAt_const) (hz.smooth χ 0)
  exact ⟨this, fun h => hz.full (sub_pos.mpr h) _⟩

end Same

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.Zoom
