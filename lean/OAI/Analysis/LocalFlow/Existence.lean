module

public import OAI.Analysis.LocalFlow.Uniqueness

/-!
# Smooth local solutions of a time-dependent ODE

The data consist of an external parameter, a starting time and an initial value.
Solving the integral equation on a fixed interval lets us vary all three together
with the elapsed time.
-/

@[expose] public section

open Filter Set Function Metric
open scoped ContDiff Topology

noncomputable section

namespace OAI.Analysis.LocalFlow

universe u

variable {E K : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]

/-- A smooth family of solutions on a common time interval for initial data near `z`. -/
structure LocalSolution (W : InitialData E K → E) (z : InitialData E K) where
  radius : ℝ
  radius_pos : 0 < radius
  domain : Set (InitialData E K)
  mem_domain : z ∈ domain
  isOpen_domain : IsOpen domain
  solution : TimedData E K → E
  initial_value (x) : x ∈ domain → solution (x, 0) = x.2.2
  smooth (x : InitialData E K) (hx : x ∈ domain) (t : ℝ) (ht : t ∈ Ioo (-radius) radius) :
    ContDiffAt ℝ ∞ solution (x, t)
  hasDerivAt (x : InitialData E K) (hx : x ∈ domain) (t : ℝ) (ht : t ∈ Ioo (-radius) radius) :
    HasDerivAt (fun s => solution (x, s)) (W (x.1, x.2.1 + t, solution (x, t))) t

omit [CompleteSpace K] in
theorem hasDerivAt_of_rescaled_solution {W : InitialData E K → E} {H : ContDiff ℝ ∞ W}
    {p : Curve E} {x : InitialData E K} {δ t : ℝ} (pos : 0 < δ)
    (a : IntegralEquation.residual W H ((x, δ), p) = 0) (u : t ∈ Ioo (-δ) δ) :
    HasDerivAt (fun s => extendCurve p (s / δ))
      (W (x.1, x.2.1 + t, extendCurve p (t / δ))) t := by
  have k : t / δ ∈ Ioo (-1 : ℝ) 1 := by
    rw [mem_Ioo, lt_div_iff₀ pos, div_lt_iff₀ pos]
    simpa using u
  have i := IntegralEquation.hasDerivAt_scaled a
    (Ioo_subset_Ioo (show (-2 : ℝ) ≤ -1 by norm_num) (show (1 : ℝ) ≤ 2 by norm_num) k)
  have d : HasDerivAt (fun t : ℝ => t / δ) δ⁻¹ t := by
    simpa using (hasDerivAt_id' t).div_const δ
  have c := i.scomp t d
  rw [smul_smul, inv_mul_cancel₀ pos.ne', one_smul, show δ * (t / δ) = t by field_simp] at c
  exact c

open IntegralEquation

/-- A smooth vector field gives a smooth local solution around any initial datum. -/
theorem exists_smooth_local_solution {W : InitialData E K → E} (H : ContDiff ℝ ∞ W)
    (z : InitialData E K) : Nonempty (LocalSolution W z) := by
  obtain ⟨Q, _, hQ⟩ := exists_smooth_family W H z
  obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hQ
  let one : timeInterval := ⟨1, by norm_num [timeInterval]⟩
  let f (p : TimedData E K) := Q p one
  have local_eq : ∀ x ∈ ball z δ, ∀ t ∈ Icc (-δ) δ,
      ContDiffAt ℝ ∞ Q (x, t) ∧ residual W H ((x, t), Q (x, t)) = 0 := by
    intro x hx t ht
    apply h
    rw [mem_closedBall, Prod.dist_eq, max_le_iff]
    exact ⟨(mem_ball.mp hx).le, by simpa [Real.dist_eq, abs_le] using ht⟩
  have endpoint : δ ∈ Icc (-δ) δ := right_mem_Icc.mpr (by linarith)
  have scaled (x) (hx : x ∈ ball z δ) :
      ∀ t ∈ Ioo (-δ) δ, f (x, t) = extendCurve (Q (x, δ)) (t / δ) := by
    intro t ht
    have bound : |t / δ| ≤ 1 := by
      rw [abs_le, le_div_iff₀ hδ, div_le_iff₀ hδ]
      simpa using Ioo_subset_Icc_self ht
    have eq := rescale (local_eq x hx δ endpoint).2
      (local_eq x hx t (Ioo_subset_Icc_self ht)).2 (t / δ) bound (by field_simp)
      (show (1 : ℝ) ∈ Ioo (-2 : ℝ) 2 by norm_num)
    rw [mul_one] at eq
    exact (extendCurve_apply one _).symm.trans eq
  refine ⟨⟨δ, hδ, ball z δ, mem_ball_self hδ, isOpen_ball, f, ?_, ?_, ?_⟩⟩
  · intro x hx
    rw [scaled x hx 0 (by simp [hδ]), zero_div]
    exact initial_value (local_eq x hx δ endpoint).2
  · intro x hx t ht
    exact (ContinuousMap.evalCLM (M := E) ℝ one).contDiff.contDiffAt.comp _
      (local_eq x hx t (Ioo_subset_Icc_self ht)).1
  · intro x hx t ht
    rw [scaled x hx t ht]
    exact (hasDerivAt_of_rescaled_solution hδ (local_eq x hx δ endpoint).2 ht)
      |>.congr_of_eventuallyEq (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) (scaled x hx))

end OAI.Analysis.LocalFlow
