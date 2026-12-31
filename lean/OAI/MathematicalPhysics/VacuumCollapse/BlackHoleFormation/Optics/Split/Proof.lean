module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split.API
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split.Run
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split.Cert

/-!
# Selection by second-order cost, and conclusion

Classify the limits of winners. By rigidity the only freedom is the initial
angular direction. Compare upper and lower calibrations through second order:
the cone costs reward *squared* axial momentum with a strictly positive
coefficient. Since the competitor maximizes this momentum square and is on
the shorter side, the winner must maximize it too. At one-sided endpoint
trials (`β = 1`) the winner also has to point to the shorter side.

This classifies the signs we need without proving uniqueness or regularity
of the winners themselves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

open scoped SmoothBranching.RealArith SmoothBranching.RealLinear

set_option autoImplicit false

noncomputable section

open Filter Set Real
open scoped Matrix ContDiff Topology

namespace Optics.Split

variable [Orbit] {C : ℝ} {l : Ultrafilter (Trial C)}
open Orbit (b)

namespace Run

/-- The run with its limit trip and limiting semicircle. -/
structure Witness (R : Run l) where
  c : Trip
  q : Circle
  lim : R.Limit c
  axis : q.e = R.r.e
  src : q.p = R.r.p
  model : ∀ s ∈ seg, (c.state 0 R.r.e s).Model q

lemma witness (R : Run l) : Nonempty (Witness R) := by
  obtain ⟨c, h⟩ := R.limit R.upper
  obtain ⟨q, ax, src, m⟩ := Trip.rigidity h.good h.cheap h.causal
  exact ⟨⟨c, q, h, ax, src, m⟩⟩

namespace Witness

variable {R : Run l} (w : Witness R)

lemma compare {d : Trial C → ℝ} {t : ℝ} (ld : Conv l.toFilter d t)
    (length : ∀ᶠ i in l.toFilter, ∀ (L dL : ℝ → ℝ),
      Course i.trip.n i.trip.dn L dL → π - i.a^2 * d i ≤ L 1) :
    R.r.gain 0 R.β ≤ w.q.gain 0 t := by
  apply le_of_forall_pos_le_add
  intro slack hs
  let ε := slack / 2
  have he : 0 < ε := by unfold ε; rarith [hs]

  have paid : ∀ᶠ i in l.toFilter, ∀ s ∈ seg,
      0 ≤ (i.trip.state i.a i.e s).surplus w.q + ε*i.a^2 := by
    apply eventually_seg
    intro s hs x hx h
    have low := State.lower (w.lim.move s hs x hx h) (w.model x hx) he
    exact low.mono fun i lb => lb
      (i.wins.toGood.state_good i.axis _ (hs i)) (i.wins.causal _ (hs i))

  apply le_of_tendsto_of_tendsto (R.r.lim_gain R.spin R.limβ)
    ((w.q.lim_gain R.spin ld).add_const slack)
  filter_upwards [length, paid, R.upper ε he,
    (w.q.lim_impact R.spin).eventually (lt_mem_nhds b_pos)]
    with i len lower upper pos
  obtain ⟨L, dL, course, _, budget⟩ := Trip.available i.wins.toGood pos lower
  apply le_of_mul_le_mul_left _ (pow_pos i.spin.1 2)
  unfold ε at upper budget
  rarith [pos * len L dL course, budget (d i), upper]

lemma momentum : w.q.ell = R.r.ell * (R.r.v ⬝ᵥ w.q.v) := by
  rw [Circle.ell, w.axis, w.src, ← smul_dot, R.aligned.axial, smul_dot]

lemma square : w.q.ell^2 = R.r.ell^2 := by
  apply le_antisymm
  · rw [w.momentum, mul_pow]
    have h := dot_cauchy R.r.v w.q.v
    rw [R.r.ortho.vv, w.q.ortho.vv, one_mul] at h
    rarith [h * sq_nonneg R.r.ell]
  · have h := w.compare R.limβ (Eventually.of_forall fun i _ _ course =>
      course.direct i.ortho i.angle i.wins.sourceN i.wins.targetN)
    rw [Circle.gain_zero, Circle.gain_zero] at h
    exact le_of_mul_le_mul_right (by rarith [h]) Orbit.sign

lemma magnitude : 3 ≤ |w.q.ell| := by
  rw [← sqrt_sq_eq_abs, w.square, sqrt_sq_eq_abs]
  exact R.aligned.large

lemma detour (neg : R.r.v ⬝ᵥ w.q.v < 0) :
    ∀ᶠ i in l.toFilter, ∀ (L dL : ℝ → ℝ), Course i.trip.n i.trip.dn L dL → π ≤ L 1 := by
  have g := w.lim.good
  have cont : ContinuousOn (fun s => phase (w.c.w s)) seg :=
    phase_cont.comp_continuousOn (fun s hs => (g.hasW s hs).continuousWithinAt)
  obtain ⟨s, hs, ang⟩ := intermediate_value_Icc zero_le_one cont
    (show 3*π/4 ∈ Icc (phase (w.c.w 0)) (phase (w.c.w 1)) by
      rw [g.sourceW, g.targetW, horizon_zero, phase_half, phase_zero]
      rlinear [pi_pos])
  have eq : w.c.n s = arc w.q.p w.q.v (3*π/4) := by
    rw [← ang]
    exact (w.model s hs).angle
  have ps : R.r.p ⬝ᵥ w.c.n s < 0 := by
    rw [← w.src, eq, w.q.ortho.cos_eq]
    exact cos_neg_of_pi_div_two_lt_of_lt (by rarith [pi_pos]) (by rarith [pi_pos])
  have vs : R.r.v ⬝ᵥ w.c.n s < 0 := by
    rw [eq, arc, w.src, dotProduct_add, dot_smul, dot_smul,
      R.r.ortho.vp, mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg
      (sin_pos_of_pos_of_lt_pi (by rarith [pi_pos]) (by rarith [pi_pos])) neg
  have lim : Conv l.toFilter (fun i => i.trip.n s) (w.c.n s) := (w.lim.point s hs).n
  filter_upwards [(lim_dot R.src lim).eventually (gt_mem_nhds ps),
    (lim_dot R.dir lim).eventually (gt_mem_nhds vs)] with i p v L dL course
  exact course.indirect i.angle i.wins.sourceN i.wins.targetN hs
    (le_of_lt p) (le_of_lt v)

lemma forward (h : R.β = 1) : 0 < R.r.v ⬝ᵥ w.q.v := by
  rcases lt_trichotomy (R.r.v ⬝ᵥ w.q.v) 0 with neg | z | pos
  · have hn := w.compare (d := fun _ => 0) tendsto_const_nhds
      ((w.detour neg).mono fun i hi L dL course => by
        rw [mul_zero, sub_zero]
        exact hi L dL course)
    rw [h, Circle.gain_zero, Circle.gain_zero, w.square] at hn
    rarith [hn, b_pos]
  · have m := w.magnitude
    rw [w.momentum, z, mul_zero] at m
    rlinear [m]
  · exact pos

lemma sign (h : R.β = 1) : 0 < R.r.ell * w.q.ell := by
  have nz : R.r.ell ≠ 0 := by rlinear [R.aligned.large]
  rw [w.momentum, ← mul_assoc, ← sq]
  exact mul_pos (sq_pos_of_ne_zero nz) (w.forward h)

lemma out : w.c.dw 1 < 0 :=
  neg_pos.mp (w.model 1 seg_one).out

lemma mark : w.c.mark R.r.e = w.q.ell := by
  have m := w.model 1 seg_one
  have n : w.c.n 1 = w.q.point (w.c.w 1) := m.angle
  have d : w.c.dn 1 = (-w.c.dw 1 * T (w.c.w 1)) • w.q.dir (w.c.w 1) := m.vel
  rw [Trip.mark, n, d, w.lim.good.targetW, T_zero, dot_smul,
    ← w.axis, w.q.ell_here 0, div_eq_iff (neg_pos.mpr w.out).ne']
  rarith

lemma lim_mark : Conv l.toFilter (fun i => i.trip.mark i.e) w.q.ell := by
  have h := w.lim.point 1 seg_one
  rw [← w.mark]
  exact (lim_dot (lim_cross h.e h.n) h.dn).div h.dw.neg (neg_pos.mpr w.out).ne'

end Witness
end Run

def Trial.Selected (i : Trial C) : Prop :=
  i.trip.dw 1 < 0 ∧ 2 < |i.trip.mark i.e| ∧
    (i.β = 1 → 0 < i.ell * i.trip.mark i.e)

lemma select_limit (h : Conv l.toFilter Trial.a 0) :
    ∀ᶠ i in l.toFilter, i.Selected := by
  obtain ⟨R⟩ := Run.exists_of_spin h
  obtain ⟨w⟩ := R.witness
  have sign : ∀ᶠ i in l.toFilter, i.β = 1 → 0 < i.ell * i.trip.mark i.e := by
    by_cases h : R.β = 1
    · filter_upwards [(R.ell.mul w.lim_mark).eventually (lt_mem_nhds (w.sign h))]
        with i p _ using p
    · filter_upwards [R.limβ.eventually_ne h] with i ne e using (ne e).elim
  have large : 2 < |w.q.ell| := by rlinear [w.magnitude]
  filter_upwards [(w.lim.point 1 seg_one).dw.eventually (gt_mem_nhds w.out),
    w.lim_mark.abs.eventually (lt_mem_nhds large), sign] with i n m s using ⟨n, m, s⟩

lemma select (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i : Trial C, i.a < δ → i.Selected := by
  have h : {i : Trial C | i.Selected} ∈ comap Trial.a (𝓝 0) :=
    mem_iff_ultrafilter.mpr fun _ hl => select_limit (tendsto_iff_comap.mpr hl)
  obtain ⟨s, hs, good⟩ := mem_comap.mp h
  obtain ⟨δ, hp, small⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨δ, hp, fun i hi => good ?_⟩
  change i.a ∈ s
  exact small (by rw [Metric.mem_ball]; rlinear [i.spin.1, hi])

end Optics.Split

end

/-!
# Antipodal splitting: conclusion

Join the two short-arc tests from `select`. The selection result along
this tiny path is enough: no need to prove transverse endpoint dependence
of reduced phases, nor to do the finite-dimensional critical point analysis
to track individual rays as the targets move.
-/

noncomputable section

open Filter Set Real
open scoped Matrix ContDiff Topology

section
namespace Optics.Split

open Orbit (b)

def Circle.flip (r : Circle) : Circle := ⟨r.e, r.p, -r.v, r.axis, r.ortho.neg⟩

section
variable [Orbit]

lemma Circle.ell_flip (r : Circle) : r.flip.ell = -r.ell := by
  dsimp only [ell, flip]
  rw [dotProduct_neg, mul_neg]

lemma Circle.aligned_flip {r : Circle} (h : r.Aligned) : r.flip.Aligned := by
  constructor
  · rw [r.ell_flip]
    dsimp only [flip]
    rw [h.axial, neg_smul, smul_neg, neg_neg]
  · rw [r.ell_flip, abs_neg]
    exact h.large

lemma aligned_exists (e p : E) (he : e ⬝ᵥ e = 1) (hp : p ⬝ᵥ p = 1)
    (band : |e ⬝ᵥ p| ≤ 1/2) :
    ∃ r : Circle, r.e = e ∧ r.p = p ∧ r.Aligned ∧ 0 < r.ell := by
  let c := mag (e ⨯₃ p)
  have sq : c^2 = (e ⨯₃ p) ⬝ᵥ (e ⨯₃ p) := mag_sq _
  have large : 3/4 ≤ c := by
    apply le_of_sq_le_sq _ (mag_nn _)
    rw [sq, cross_sq, he, hp]
    obtain ⟨l,u⟩ := abs_le.mp band
    rarith [l * u]
  have pos : 0 < c := by rarith [large]
  let v := c⁻¹ • (e ⨯₃ p)
  have ax : c • v = e ⨯₃ p := by
    unfold v
    rw [smul_smul, mul_inv_cancel₀ pos.ne', one_smul]
  have dot : (e ⨯₃ p) ⬝ᵥ v = c := by
    unfold v
    rw [dot_smul, ← sq]
    rarith [mul_inv_cancel₀ pos.ne' * c]
  have o : Ortho p v := by
    refine ⟨hp, ?_, ?_⟩
    · rw [← ax, smul_dot] at dot
      exact mul_left_cancel₀ pos.ne' (by rw [dot, mul_one])
    · unfold v
      rw [dot_smul, dot_cross_self, mul_zero]
  let r : Circle := ⟨e, p, v, he, o⟩
  have eq : r.ell = b*c := congrArg (b * ·) dot
  have big : 3 ≤ r.ell := by
    rarith [eq, Orbit.range.1 * pos, large]
  refine ⟨r, rfl, rfl, ⟨?_, by rlinear [big]⟩, by rarith [big]⟩
  rw [eq, mul_smul]
  exact congrArg (b • ·) ax.symm

lemma split_result : Result := by
  refine ⟨G, G_smooth, G_zero, fun C => ?_⟩
  obtain ⟨δ, hp, small⟩ := select C
  refine ⟨min δ 1, by rlinear [hp], ?_⟩
  intro a ha e p he hp' band
  have spin : a ∈ Ioo 0 1 := by rlinear [ha]
  have tiny : a < δ := by rlinear [ha]
  obtain ⟨r, rfl, rfl, aligned, pos⟩ := aligned_exists e p he hp' band
  refine ⟨fun s => arc r.p r.v (π + a^2 * s),
    (arc_cont _ _).comp (continuous_const.add (continuous_const.mul continuous_id)),
    fun s => (r.ortho.rotate _).pp, ?_⟩
  intro s hs c wins
  rcases le_total s 0 with sn | sp
  · have h : c.Wins G C a r.e r.p (arc r.p r.v (π - a^2 * (-s))) := by
      rw [mul_neg, sub_neg_eq_add]
      exact wins
    obtain ⟨out, mag, sign⟩ :=
      small ⟨r, aligned, a, -s, spin, by change -s ∈ Icc _ _; rlinear [hs, sn], c, h⟩ tiny
    refine ⟨out, mag, fun eq => ?_, by rlinear [sn]⟩
    have m : 2 < |c.mark r.e| := mag
    have prod : 0 < r.ell * c.mark r.e := sign (show -s = 1 by rlinear [eq])
    rlinear [m, pos_of_mul_pos_right prod pos.le]
  · have target : arc r.p (-r.v) (π - a^2*s) = arc r.p r.v (π + a^2*s) := by
      unfold arc
      rw [cos_pi_sub, add_comm π, cos_add_pi, sin_pi_sub, sin_add_pi, smul_neg, ← neg_smul]
    have h : c.Wins G C a r.e r.p (arc r.p (-r.v) (π - a^2*s)) := by
      rw [target]
      exact wins
    obtain ⟨out, mag, sign⟩ :=
      small ⟨r.flip, r.aligned_flip aligned, a, s, spin, ⟨sp, hs.2⟩, c, h⟩ tiny
    refine ⟨out, mag, by rlinear [sp], fun eq => ?_⟩
    have m : 2 < |c.mark r.e| := mag
    have prod : 0 < r.flip.ell * c.mark r.e := sign eq
    rw [r.ell_flip, neg_mul, ← mul_neg] at prod
    rlinear [m, pos_of_mul_pos_right prod pos.le]

end

public theorem calibration : Result := by
  obtain ⟨_⟩ := Cert.orbit_exists
  exact split_result

public lemma provide : Law := ⟨calibration⟩

end Optics.Split
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Optics.Split.provide
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
