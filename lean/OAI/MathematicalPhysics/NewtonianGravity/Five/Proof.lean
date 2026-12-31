module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.PropagationSpec
import OAI.MathematicalPhysics.NewtonianGravity.Five.Bridge
import OAI.MathematicalPhysics.NewtonianGravity.Five.Compare
import Mathlib.Analysis.Convex.Integral
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Passing to limits in propagation

This file proves Theorems 1.1 and 1.2 and the directional coupling refinements
of §6.

* For the finite-time result, as in §4 it is enough to prove a submeasure result
  for every cluster limit. This follows directly from the finite-time bridge and
  the geometric edge constraints. The passage to uniform convergence uses the
  product-filter form of varying-time convergence.
* As in §6 we apply this result, the classical virial argument and diagonalization
  for the attainment step at long times.
* For the rest of the long-time claims: using the long-time bridge we have the
  directional coupling (refined to launch z). This implies the lower bounds and
  no-mismatch at infinity by a general transfer property for events upward closed
  in the averaging order.
* The joint lower bound at any speed is a consequence of directionality and
  openness (we thus get these theorems in a different order than in §6).
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Five

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

open Topology Filter Set MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : System E}

/-! ## Finite-time propagation -/

section Finite

open scoped OnePoint

variable [MeasurableSpace E] [BorelSpace E]
    {ι : Type} {l : Filter ι}
    {h : ι → ℝ} {ψ : ι → State E} {μ : ProbabilityMeasure (E × E)}
    {τ : ι → ℝ} {Λ : ProbabilityMeasure (K E)}

private lemma restrict_initial (hi : Initial l h ψ μ) {m : Filter ι} (hm : m ≤ l) :
    Initial m h ψ μ := ⟨hi.small.mono_left hm, hi.init.mono_left hm⟩

private theorem submeasure (hi : Initial l h ψ μ)
    {t : ℝ} (ht : Tendsto τ l (𝓝 t))
    (hΛ : MapClusterPt Λ l (fun i => S.joint (h i) (ψ i) (τ i))) :
    (μ.toMeasure.restrict (S.good t)).map (S.F t) ≤ Λ.toMeasure ∧
      (∀ᵐ k ∂Λ.toMeasure, k.1 = ∞ → k.2 = ∞) := by
  -- Work along an ultrafilter to settle time direction (allows both at 0).
  obtain ⟨u, hu, hl⟩ := mapClusterPt_iff_ultrafilter.mp hΛ
  obtain ⟨s, hs⟩ : ∃ s : Side, ∀ᶠ i in u, 0 ≤ s.time (τ i) := by
    rcases (Ultrafilter.eventually_or (f := u)).mp
        (.of_forall fun i => le_total 0 (τ i)) with h | h
    · exact ⟨.future, h⟩
    · exact ⟨.past, h.mono fun _ hi => neg_nonneg.mpr hi⟩
  have ht' : Tendsto (fun i => s.time (τ i)) u (𝓝 (s.time t)) :=
    (s.continuous_time.tendsto _).comp (ht.mono_left hu)
  have ht₀ := ge_of_tendsto ht' hs
  obtain ⟨p, hμ, hl', he⟩ := S.finiteBridge K.uniformContinuous_emb continuous_id (fun _ => rfl)
    (restrict_initial hi hu) s
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht' hs)
    (Λ := Λ) (by simp only [s.time_time]; exact hl)
  rw [← hl']
  constructor
  · refine Measure.le_iff.mpr fun A hA => ?_
    have hF := S.measurable_F t
    have hm := (hA.preimage hF).inter (S.measurableSet_good t)
    rw [Measure.map_apply hF hA, Measure.restrict_apply (hA.preimage hF), ← hμ,
      Measure.map_apply measurable_fst hm, Measure.map_apply measurable_snd hA]
    apply measure_mono_ae
    filter_upwards [he] with q hq using fun ⟨hz, hg⟩ => by
      have eq := hq.eq_F ht₀ (by rwa [s.time_time]) continuous_id (fun _ => rfl)
      rw [id_eq, s.time_time] at eq
      exact show q.2 ∈ A from eq.symm ▸ hz
  · rw [ae_map_iff measurable_snd.aemeasurable]
    · filter_upwards [he] with q hq
      rw [show (K.emb (E := E)) = K.scaleEmb 1 by ext z : 1; simp [K.scaleEmb]] at hq
      obtain ⟨c, hc⟩ := exists_gt (1 + s.time t)
      apply hq.no_mismatch self_mem_nhdsWithin ((add_pos_of_pos_of_nonneg zero_lt_one ht₀).trans hc)
      simp only [mul_one]
      exact (continuous_const.add continuous_id).continuousWithinAt (ge_mem_nhds hc)
    · exact (measurableSet_eq_fun measurable_fst measurable_const).imp
        (measurableSet_eq_fun measurable_snd measurable_const)

private theorem uniform_tests {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {F : ι → ℝ → ProbabilityMeasure X} {G : ℝ → ProbabilityMeasure X}
    {I : Set ℝ} (hc : IsCompact I)
    (h : ∀ t ∈ I, Tendsto (Function.uncurry F) (l ×ˢ 𝓝[I] t) (𝓝 (G t))) :
    UniformTests F G l I :=
  fun ϕ => uniform_of_prod hc fun t ht =>
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (h t ht)
      (ContinuousMap.equivBoundedOfCompact _ _ ϕ)

private lemma reindex (hi : Initial l h ψ μ)
    {κ : Type} {m : Filter κ} {u : κ → ι} (hu : Tendsto u m l) :
    Initial m (h ∘ u) (ψ ∘ u) μ := ⟨hi.small.comp hu, hi.init.comp hu⟩

private theorem finite_tendsto (hi : Initial l h ψ μ) {t : ℝ}
    (hg : ∀ᵐ z ∂μ.toMeasure, z ∈ S.good t) (ht : Tendsto τ l (𝓝 t)) :
    Tendsto (fun i => S.joint (h i) (ψ i) (τ i)) l (𝓝 (S.classical t μ)) ∧
    Tendsto (fun i => S.position (h i) (ψ i) (τ i)) l (𝓝 (K.fstLaw (S.classical t μ))) ∧
    Tendsto (fun i => S.momentum (h i) (ψ i) (τ i)) l (𝓝 (K.sndLaw (S.classical t μ))) := by
  suffices hj : Tendsto (fun i => S.joint (h i) (ψ i) (τ i)) l (𝓝 (S.classical t μ)) from
    ⟨hj, Compare.marginals hi.small hj⟩
  refine tendsto_nhds_of_unique_mapClusterPt fun Λ hΛ => ?_
  have le : (S.classical t μ).toMeasure ≤ Λ.toMeasure := by
    have h := (submeasure hi ht hΛ).1
    rw [Measure.restrict_eq_self_of_ae_mem hg] at h
    rw [S.classical_def]
    exact h
  exact ProbabilityMeasure.toMeasure_injective
    (Measure.eq_of_le_of_measure_univ_eq le (measure_univ.trans measure_univ.symm)).symm

public theorem System.finiteTheory (S : System E) : S.FiniteTheory where
  submeasure hi _ _ ht _ hΛ := submeasure hi ht hΛ
  tendsto hi _ hg _ ht := finite_tendsto hi hg ht
  uniform := by
    intro ι l h ψ μ hi I hc hg
    have hp (t) (ht : t ∈ I) :=
      finite_tendsto (l := l ×ˢ 𝓝[I] t) (reindex hi tendsto_fst)
        (hg t ht) (tendsto_snd.mono_right nhdsWithin_le_nhds)
    exact ⟨uniform_tests hc fun t ht => (hp t ht).1,
      uniform_tests hc fun t ht => (hp t ht).2.1,
      uniform_tests hc fun t ht => (hp t ht).2.2⟩

end Finite

/-!
## Choosing times for attainment

This is the classical argument for the sharpness assertions at long times
(§6). We use the virial inequality under the ordering assumption (1.3),
integrating on a rescaled time interval. As in the paper this gives the
bound on energy in terms of asymptotic velocity. Moreover we show time averages of
momentum squared on [n, 2n] (n a positive integer) are bounded for a complete
trajectory with finite asymptotic velocity.

Assume now almost surely launches in Ω with no collisions in this direction.
Under (1.3) we select a sequence of times with tightness (in momentum) on the
non-escaping launches. In a classical limit along these times, the momentum
marginal's mass at infinity is at most the escape mass. The scaled position
marginal simply equals the asymptotic velocity distribution, even without
(1.3). Finally, diagonalize, using finite-time propagation.
-/

section Classical

open scoped InnerProductSpace

private abbrev avg : Measure ℝ := volume.restrict (Ioc 1 2)

local instance : IsProbabilityMeasure avg :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num⟩

section Virial

/-- For pointwise convergence of convex functions near x to a differentiable
limit, derivatives converge by bounding them by chord slopes. -/
private theorem slope_limit {X : Set ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, ConvexOn ℝ X (f n))
    (hg : ∀ y ∈ X, Tendsto (fun n => f n y) atTop (𝓝 (g y)))
    {x : ℝ} (hx : X ∈ 𝓝 x)
    {d : ℕ → ℝ} (hd : ∀ n, HasDerivAt (f n) (d n) x)
    {m : ℝ} (hm : HasDerivAt g m x) :
    Tendsto d atTop (𝓝 m) := by
  have hs := mem_of_mem_nhds hx
  have lim (y) (hy : y ∈ X) :
      Tendsto (fun n => slope (f n) x y) atTop (𝓝 (slope g x y)) :=
    ((hg y hy).sub (hg x hs)).const_smul _
  rw [hasDerivAt_iff_tendsto_slope_left_right] at hm
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨y, hly, hy, h⟩ := ((hm.1.eventually (lt_mem_nhds hb)).and
      (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds hx))).exists
    filter_upwards [(lim y h).eventually (lt_mem_nhds hly)] with n hn
    rw [slope_comm] at hn
    exact lt_of_lt_of_le hn ((hf n).slope_le_of_hasDerivAt h hs hy (hd n))
  · obtain ⟨y, hly, hy, h⟩ := ((hm.2.eventually (gt_mem_nhds hb)).and
      (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds hx))).exists
    filter_upwards [(lim y h).eventually (gt_mem_nhds hly)] with n hn
    exact lt_of_le_of_lt ((hf n).le_slope_of_hasDerivAt hs h hy (hd n)) hn

/-- A virial estimate on unit time scales. -/
private theorem virial (x v w : ℕ → ℝ → E)
    (hx : ∀ n t, 0 < t → HasDerivAt (x n) (v n t) t)
    (hv : ∀ n t, 0 < t → HasDerivAt (v n) (w n t) t)
    {c r : ℝ} (hc : 0 < c)
    (low : ∀ n t, 0 < t → c * ‖v n t‖ ^ 2 ≤
      2 * (⟪x n t, w n t⟫_ℝ + ⟪v n t, v n t⟫_ℝ - r))
    {a : E} (ha : ∀ t, 0 < t → Tendsto (fun n => x n t) atTop (𝓝 (t • a))) :
    c * ‖a‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 - r) ∧
    ∃ K : ℝ, ∀ n, ∫⁻ t, ENNReal.ofReal (‖v n t‖ ^ 2) ∂avg ≤ ENNReal.ofReal K := by
  let y n t := ‖x n t‖ ^ 2 - t ^ 2 * r
  let y' n t := 2 * (⟪x n t, v n t⟫_ℝ - t * r)
  let y'' n t := 2 * (⟪x n t, w n t⟫_ℝ + ⟪v n t, v n t⟫_ℝ - r)
  have quad (t : ℝ) : HasDerivAt (fun t => t ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have d₁ n t (ht : 0 < t) : HasDerivAt (y n) (y' n t) t := by
    rw [show y' n t = 2 * ⟪x n t, v n t⟫_ℝ - 2 * t * r by unfold y'; vector]
    exact (hx n t ht).norm_sq.sub ((quad t).mul_const _)
  have d₂ n t (ht : 0 < t) : HasDerivAt (y' n) (y'' n t) t := by
    have h := (hasDerivAt_id' t).mul_const r
    rw [one_mul] at h
    exact (((hx n t ht).inner ℝ (hv n t ht)).sub h).const_mul _
  have cv n : ConvexOn ℝ (Ioi 0) (y n) :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
      (fun t ht => (d₁ n t ht).continuousAt.continuousWithinAt)
      (fun t ht => (d₁ n t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => (d₂ n t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => (mul_nonneg hc.le (sq_nonneg _)).trans (low n t (interior_subset ht)))
  have ly (t) (ht : 0 < t) : Tendsto (fun n => y n t) atTop (𝓝 (t ^ 2 * (‖a‖ ^ 2 - r))) := by
    have h := ((ha t ht).norm.pow 2).sub_const (t ^ 2 * r)
    rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow, ← mul_sub] at h
    exact h
  have dy (t) (ht : 0 < t) : Tendsto (fun n => y' n t) atTop (𝓝 (2 * t * (‖a‖ ^ 2 - r))) :=
    slope_limit cv ly (Ioi_mem_nhds ht) (fun n => d₁ n t ht) ((quad t).mul_const _)
  have l : Tendsto (fun n => y' n 2 - y' n 1) atTop (𝓝 (2 * (‖a‖ ^ 2 - r))) := by
    have h := (dy _ zero_lt_two).sub (dy _ zero_lt_one)
    rw [← sub_mul, ← mul_sub, show (2 : ℝ) - 1 = 1 by norm_num, mul_one] at h
    exact h

  have hab : (1 : ℝ) ≤ 2 := by norm_num
  have hc' n : ContinuousOn (v n) (Icc 1 2) := fun t ht =>
    (hv n t (zero_lt_one.trans_le ht.1)).continuousAt.continuousWithinAt
  have hi n : Integrable (fun t => ‖v n t‖ ^ 2) avg :=
    ((hc' n).norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have upper n : c * (∫ t, ‖v n t‖ ^ 2 ∂avg) ≤ y' n 2 - y' n 1 := by
    rw [avg, ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab
      (fun t ht => (d₂ n t (zero_lt_one.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (d₂ n t (zero_lt_one.trans ht.1)).hasDerivWithinAt)
      (continuousOn_const.mul ((hc' n).norm.pow 2)).integrableOn_Icc
      (fun t ht => low n t (zero_lt_one.trans ht.1))
  constructor
  · have h := (ha 2 zero_lt_two).sub (ha 1 zero_lt_one)
    rw [show (2:ℝ) • a - (1:ℝ) • a = a by vector] at h
    refine le_of_tendsto_of_tendsto' ((h.norm.pow 2).const_mul c) l fun n =>
      le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) (upper n)
    have eq : ∫ t, v n t ∂avg = x n 2 - x n 1 := by
      rw [avg, ← intervalIntegral.integral_of_le hab]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_
        ((hc' n).intervalIntegrable_of_Icc hab)
      rw [uIcc_of_le hab]
      exact fun t ht => hx n t (zero_lt_one.trans_le ht.1)
    rw [← eq]
    have cn : ConvexOn ℝ univ (fun z : E => ‖z‖ ^ 2) :=
      convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
    exact cn.map_integral_le (continuous_norm.pow 2).continuousOn isClosed_univ
      (.of_forall fun _ => trivial) ((hc' n).integrableOn_Icc.mono_set Ioc_subset_Icc_self) (hi n)
  · obtain ⟨B, hB⟩ := l.bddAbove_range
    refine ⟨B / c, fun n => ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hc).mpr ((upper n).trans (hB ⟨n, rfl⟩)))

end Virial

private lemma rpow_rule {a : ℝ} (ha : 0 < a) (r : ℝ) :
    r ^ (-a - 2) * r ^ 2 = r ^ (-a) := by
  rcases eq_or_ne r 0 with rfl | h
  · rw [zero_pow (by decide), mul_zero, Real.zero_rpow (neg_ne_zero.mpr ha.ne')]
  · rw [← Real.rpow_add_natCast h, Nat.cast_ofNat, sub_add_cancel]

/-- Homogeneity and the ordering compare radial force with potential. -/
private lemma force_bound {θ : ℝ}
    (ho : ∀ i, 0 ≤ (S.pair i).c * (θ - (S.pair i).alpha)) (x : E) :
    -θ * S.pot x ≤ ⟪x, S.force x⟫_ℝ := by
  rw [System.force, System.pot, inner_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let P := S.pair i
  change -θ * P.pot x ≤ ⟪x, P.force x⟫_ℝ
  rw [Pair.force, Pair.pot, real_inner_smul_right, P.Q.adjoint_inner_right,
    real_inner_self_eq_norm_sq, mul_assoc (-P.alpha * _), rpow_rule P.alpha_pos]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linear_combination ho i) (Real.rpow_nonneg (norm_nonneg _) _)

private def N (n : ℕ) : ℝ := n + 1

private lemma N_pos (n) : 0 < N n := by unfold N; positivity

private lemma N_top : Tendsto N atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

private theorem bounds (ho : S.Ordered) (s : Side) {z : E × E}
    (hl : S.vf.life s z = ⊤)
    {a : E} (ha : S.asymptotic s z = a) :
    ‖z.2‖ ^ 2 / 2 - S.pot z.1 ≤ ‖a‖ ^ 2 / 2 ∧
    ∃ K : ℝ, ∀ n, ∫⁻ t, ENNReal.ofReal (‖(S.vf.flow (s.time (N n * t)) z).2‖ ^ 2) ∂avg ≤
      ENNReal.ofReal K := by
  let f n t := S.vf.flow (s.time (N n * t)) z
  have ht n t (ht : 0 < t) := S.complete s hl _ (mul_nonneg (N_pos n).le ht.le)
  have hf n t (ht' : 0 < t) :
      HasDerivAt (f n) (N n • s.time 1 • S.field (f n t)) t :=
    (S.hasDerivAt_flow s (ht n t ht')).scomp t
      (by simpa only [mul_one] using (hasDerivAt_id' t).const_mul (N n))
  let x n t := (N n)⁻¹ • (f n t).1
  let v n t := s.time 1 • (f n t).2
  let w n t := N n • S.force (f n t).1
  have hx n t (ht : 0 < t) : HasDerivAt (x n) (v n t) t := by
    rw [← inv_smul_smul₀ (N_pos n).ne' (v n t)]
    exact HasDerivAt.const_smul _ (hf n t ht).fst
  have hv n t (ht : 0 < t) : HasDerivAt (v n) (w n t) t := by
    have e : s.time 1 * s.time 1 = 1 := by cases s <;> simp
    rw [show w n t = s.time 1 • N n • s.time 1 • S.force (f n t).1 by unfold w; vector [e]]
    exact HasDerivAt.const_smul _ (hf n t ht).snd
  have lim (t) (ht : 0 < t) : Tendsto (fun n => x n t) atTop (𝓝 (t • a)) := by
    have h : Tendsto (fun n => (1 + N n * t)⁻¹ • (f n t).1) atTop (𝓝 a) := by
      apply uncoe
      rw [← ha]
      exact (S.tendsto_asymptotic s hl).comp (N_top.atTop_mul_const ht)
    have p := N_top.inv_tendsto_atTop.add_const t
    rw [zero_add] at p
    refine (p.smul h).congr fun n => ?_
    have hp : 0 < 1 + N n * t := add_pos zero_lt_one (mul_pos (N_pos n) ht)
    change ((N n)⁻¹ + t) • _ = (N n)⁻¹ • (f n t).1
    vector [N_pos n, hp]
  have e : ‖s.time 1‖ = 1 := by cases s <;> simp
  have nv n t : ‖v n t‖ = ‖(f n t).2‖ := by unfold v; rw [norm_smul, e, one_mul]
  obtain ⟨θ, hθ, ho⟩ := ho
  let r := θ * (‖z.2‖ ^ 2 / 2 - S.pot z.1)
  have res := virial (r := r) x v w hx hv (sub_pos.mpr hθ.2) (by
    intro n t ht'
    rw [real_inner_self_eq_norm_sq, nv]
    unfold x w r
    rw [real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ (N_pos n).ne']
    have he : ‖(f n t).2‖ ^ 2 / 2 - S.pot (f n t).1 = _ := S.energy_flow (ht n t ht')
    linear_combination 2 * force_bound ho (f n t).1 - 2 * θ * he) lim
  obtain ⟨energy, avg⟩ := res
  simp only [nv] at avg
  refine ⟨(mul_le_mul_iff_right₀ hθ.1).mp ?_, avg⟩
  unfold r at energy
  linear_combination energy / 2

/-- Virial comparison under (1.3) (§6, energy and speed). -/
public theorem System.energy_le (ho : S.Ordered) (s : Side) {z : E × E}
    (hl : S.vf.life s z = ⊤) {a : E} (ha : S.asymptotic s z = a) :
    ‖z.2‖ ^ 2 / 2 - S.pot z.1 ≤ ‖a‖ ^ 2 / 2 :=
  (bounds ho s hl ha).1

section Selection

open scoped ENNReal

/-- Time-average bounds which may depend arbitrarily on the launch
suffice to select times with tightness up to the probability of
the exceptional set. -/
private theorem select {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (cost : ℕ → ℝ × X → ℝ≥0∞) (hme : ∀ n, Measurable (cost n)) (A : Set X)
    (hbound : ∀ᵐ x ∂μ, x ∉ A → ∃ d : ℝ≥0∞, d < ∞ ∧
      ∀ n, ∫⁻ t, cost n (t, x) ∂avg ≤ d) :
    ∃ t : ℕ → ℝ, (∀ n, t n ∈ Ioc 1 2) ∧ ∀ a, μ A < a →
      ∃ R : ℝ≥0∞, R < ∞ ∧ ∀ n, μ {x | R < cost n (t n, x)} ≤ a := by
  let C := fun x => 1 + ⨆ n, ∫⁻ t, cost n (t, x) ∂avg
  have hc : Measurable C :=
    measurable_const.add (Measurable.iSup fun n => (hme n).lintegral_prod_left')
  -- Normalize costs to bound the time average by 1 for each launch.
  let w := fun n (p : ℝ × X) => cost n p / C p.2
  have hw (n) : Measurable (w n) := (hme n).div (hc.comp measurable_snd)
  have hw_avg (n x) : ∫⁻ t, w n (t, x) ∂avg ≤ 1 := by
    have hmc : Measurable fun t => cost n (t, x) :=
      (hme n).comp (measurable_id.prodMk measurable_const)
    simp only [w, div_eq_mul_inv, lintegral_mul_const _ hmc]
    apply le_trans _ (ENNReal.div_self_le_one (a := C x))
    exact mul_le_mul_left
      (le_add_left (le_iSup (fun n => ∫⁻ t, cost n (t, x) ∂avg) n)) _
  have pick (n) : ∃ t ∈ Ioc 1 2, ∫⁻ x, w n (t, x) ∂μ ≤ 2 := by
    by_contra! hn
    apply (by norm_num : ¬ (2 : ℝ≥0∞) ≤ 1)
    calc
      _ = ∫⁻ _t, 2 ∂avg := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ t, ∫⁻ x, w n (t, x) ∂μ ∂avg := by
        apply lintegral_mono_ae
        exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => (hn t ht).le
      _ = ∫⁻ x, ∫⁻ t, w n (t, x) ∂avg ∂μ := lintegral_lintegral_swap (hw n).aemeasurable
      _ ≤ ∫⁻ _x, 1 ∂μ := lintegral_mono (hw_avg n)
      _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
  choose t ht htw using pick
  refine ⟨t, ht, ?_⟩
  intro a ha
  -- If C<k, Markov bounds the mass above cost k² by 2/k;
  -- C≥k everywhere left over.
  let B := fun k : ℕ => {x | k ≤ C x}
  have hsmall : μ (⋂ k, B k) < a := by
    apply lt_of_le_of_lt (measure_mono_ae ?_) ha
    refine hbound.mono fun x hx hxB => ?_
    by_contra hxA
    obtain ⟨d, hd, hd'⟩ := hx hxA
    have : C x < ∞ := ENNReal.add_lt_top.mpr ⟨by simp, (iSup_le hd').trans_lt hd⟩
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt this.ne
    exact hk.not_ge (mem_iInter.mp hxB k)
  have hB : Tendsto (fun k => μ (B k)) atTop (𝓝 (μ (⋂ k, B k))) :=
    tendsto_measure_iInter_atTop
      (fun k => (measurableSet_le measurable_const hc).nullMeasurableSet)
      (fun _ _ h x hx => show _ ≤ C x from (Nat.cast_le.mpr h).trans hx) ⟨0, measure_ne_top _ _⟩
  have he : Tendsto (fun k => μ (B k) + 2 / k) atTop (𝓝 (μ (⋂ k, B k))) := by
    have i := ENNReal.tendsto_inv_nat_nhds_zero
    simpa only [div_eq_mul_inv, two_mul, add_zero] using hB.add (i.add i)
  obtain ⟨k, hk₀, hk⟩ := ((eventually_gt_atTop 0).and (he.eventually (gt_mem_nhds hsmall))).exists
  refine ⟨k * k, ENNReal.mul_lt_top (by simp) (by simp), ?_⟩
  intro n
  have incl : {x | k * k < cost n (t n, x)} ⊆ B k ∪ {x | k ≤ w n (t n, x)} := by
    intro x hx
    rcases le_or_gt (k : ℝ≥0∞) (C x) with h | h
    · exact .inl h
    · have hp : 0 < C x := lt_of_lt_of_le one_pos le_self_add
      have hf : C x < ∞ := h.trans (by simp)
      right
      exact (ENNReal.le_div_iff_mul_le (.inl hp.ne') (.inl hf.ne)).mpr
        ((mul_le_mul_right h.le _).trans (le_of_lt hx))
  refine (measure_mono incl).trans ((measure_union_le _ _).trans (le_trans ?_ hk.le))
  have hwm := (hw n).comp (measurable_const (a := t n) |>.prodMk measurable_id)
  exact add_le_add le_rfl ((meas_ge_le_lintegral_div hwm.aemeasurable
    (Nat.cast_ne_zero.mpr hk₀.ne') (by simp)).trans (ENNReal.div_le_div_right (htw n) _))

private def speedSq (p : OnePoint E) : ℝ≥0∞ :=
  p.elim ∞ (fun v => ENNReal.ofReal (‖v‖ ^ 2))

private lemma continuous_speedSq : Continuous (speedSq (E := E)) := by
  rw [OnePoint.continuous_iff, coclosedCompact_eq_cocompact]
  exact ⟨ENNReal.tendsto_ofReal_atTop.comp
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_norm_cocompact_atTop),
    ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)⟩

variable [MeasurableSpace E] [BorelSpace E]

private theorem times (s : Side) (μ : ProbabilityMeasure (E × E))
    (hg : ∀ᵐ z ∂μ.toMeasure, z ∈ S.omega \ S.collision s) :
    ∃ τ : ℕ → ℝ, (∀ n, N n ≤ τ n) ∧
      (S.Ordered → ∀ a, μ.toMeasure (S.escape s) < a →
        ∃ V : Set (OnePoint E), IsOpen V ∧ OnePoint.infty ∈ V ∧
          ∀ n, μ.toMeasure {z | (S.F (s.time (τ n)) z).2 ∈ V} ≤ a) := by
  by_cases h : S.Ordered
  swap
  · exact ⟨N, fun _ => le_rfl, fun ho => (h ho).elim⟩
  let cost n (q : ℝ × E × E) :=
    speedSq (S.F (s.time (N n * q.1)) q.2).2
  have hm n : Measurable (cost n) :=
    continuous_speedSq.measurable.comp (S.measurable_uncurry_F.comp
      ((s.continuous_time.measurable.comp (measurable_const.mul measurable_fst)).prodMk
        measurable_snd)).snd
  obtain ⟨t, ht, hb⟩ := select μ cost hm (S.escape s) (by
    filter_upwards [hg] with z hz he
    cases ha : S.asymptotic s z with
    | infty => exact (he ((S.asymptotic_infty s).mp ha)).elim
    | coe a =>
      have hl := S.complete_of_finite s hz ha
      obtain ⟨K, hK⟩ := (bounds h s hl ha).2
      refine ⟨_, ENNReal.ofReal_lt_top, fun n => le_trans ?_ (hK n)⟩
      apply lintegral_mono_ae
      have : ∀ᵐ t ∂avg, t ∈ Ioc 1 2 := ae_restrict_mem measurableSet_Ioc
      filter_upwards [this] with t ht
      change speedSq (S.F _ z).2 ≤ _
      rw [S.F_of_mem (S.complete s hl _ (mul_pos (N_pos n) (zero_lt_one.trans ht.1)).le)]
      exact le_rfl)
  refine ⟨fun n => N n * t n, fun n => le_mul_of_one_le_right (N_pos n).le (ht n).1.le, ?_⟩
  intro _ a ha
  obtain ⟨R, hR, hr⟩ := hb a ha
  exact ⟨{p | R < speedSq p}, isOpen_lt continuous_const continuous_speedSq, hR, hr⟩

end Selection

section Attainment

open scoped OnePoint

/-- Rescale position. -/
private def zoom (t : ℝ) (w : K E) : K E :=
  (OnePoint.map (fun x => (1 + t)⁻¹ • x) w.1, w.2)

omit [FiniteDimensional ℝ E] in
private lemma continuous_zoom {t : ℝ} (ht : 0 ≤ t) : Continuous (zoom (E := E) t) :=
  (((Homeomorph.smulOfNeZero (1 + t)⁻¹ (by positivity)).onePointCongr.continuous).comp
    continuous_fst).prodMk continuous_snd

private lemma zoom_asymptotic (s : Side) {z} (hz : z ∈ S.omega \ S.collision s) :
    Tendsto (fun t => (zoom t (S.F (s.time t) z)).1) atTop (𝓝 (S.asymptotic s z)) := by
  by_cases hl : S.vf.life s z = ⊤
  · refine (S.tendsto_asymptotic s hl).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [S.F_of_mem (S.complete s hl t ht)]
    rfl
  · have he := (S.dichotomy s hz.1 hl).resolve_right hz.2
    rw [(S.asymptotic_infty s).mpr (.inl he)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (S.vf.life s z).toReal] with t ht
    have hn : s.time t ∉ S.vf.times z := by
      rw [S.vf.time_mem_times s (ENNReal.toReal_nonneg.trans ht)]
      exact not_lt.mpr ((ENNReal.ofReal_toReal hl).ge.trans (ENNReal.ofReal_le_ofReal ht))
    rw [S.F_of_notMem hn]
    rfl

private lemma map_map {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {f : X → Y} {g : Y → Z} (hg : Measurable g) (hf : Measurable f) (μ : ProbabilityMeasure X) :
    (μ.map f).map g = μ.map (g ∘ f) :=
  ProbabilityMeasure.toMeasure_injective (Measure.map_map hg hf)

variable [MeasurableSpace E] [BorelSpace E]
  {ι : Type} {l : Filter ι}
  {h : ι → ℝ} {ψ : ι → State E} {μ : ProbabilityMeasure (E × E)}

private lemma at_time (hi : Initial l h ψ μ)
    (s : Side) (hg : ∀ᵐ z ∂μ.toMeasure, z ∈ S.omega \ S.collision s)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun i => S.scaled (h i) (ψ i) s t) l
      (𝓝 (μ.map (zoom t ∘ S.F (s.time t)))) := by
  have hj := (S.finiteTheory.tendsto hi
    (hg.mono fun z hz => S.good_of_notMem_collision s z hz t ht) tendsto_const_nhds).1
  rw [S.classical_def] at hj
  rw [← map_map (continuous_zoom ht).measurable (S.measurable_F _)]
  refine (((ProbabilityMeasure.continuous_map (continuous_zoom ht)).tendsto _).comp hj).congr
    (fun i => ?_)
  exact map_map (continuous_zoom ht).measurable K.continuous_emb.measurable _

private theorem achievable (hi : Initial l h ψ μ)
    (s : Side) (hg : ∀ᵐ z ∂μ.toMeasure, z ∈ S.omega \ S.collision s) :
    ∃ (τ : ι → ℝ) (Λ : ProbabilityMeasure (K E)), Tendsto τ l atTop ∧
      Tendsto (fun i => S.scaled (h i) (ψ i) s (τ i)) l (𝓝 Λ) ∧
      K.fstLaw Λ = μ.map (S.asymptotic s) ∧
      (S.Ordered → K.sndLaw Λ {∞} ≤ μ (S.escape s)) := by
  obtain ⟨t, ht, hb⟩ := times s μ hg
  have ht₀ n := (N_pos n).le.trans (ht n)
  have hm n := (continuous_zoom (ht₀ n)).measurable.comp (S.measurable_F (s.time (t n)))
  obtain ⟨Λ, φ, hφ, hΛ⟩ := CompactSpace.tendsto_subseq (fun n => μ.map (zoom (t n) ∘ S.F (s.time (t n))))
  have ht' := (tendsto_atTop_mono ht N_top).comp hφ.tendsto_atTop
  obtain ⟨m, hm', hq⟩ := diagonal_tendsto hi.small _ (fun n => at_time hi s hg (ht₀ (φ n))) hΛ
  refine ⟨(t ∘ φ) ∘ m, Λ, ht'.comp hm', hq, ?_, ?_⟩
  · -- Scaled position converges almost surely on the classical side.
    refine tendsto_nhds_unique ((K.continuous_fstLaw.tendsto _).comp hΛ) ?_
    have hd := tendstoInDistribution_of_ae_tendsto (μ' := μ.toMeasure)
      (fun n => (measurable_fst.comp (hm (φ n))).aemeasurable)
      (S.measurable_asymptotic s).aemeasurable
      (hg.mono fun z hz => (zoom_asymptotic s hz).comp ht')
    exact hd.tendsto.congr (fun n => (map_map measurable_fst (hm (φ n)) μ).symm)
  · -- The momentum upper estimate uses the time selection.
    intro ho
    rw [← ENNReal.coe_le_coe, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
    obtain ⟨V, hv, hmV, h⟩ := hb ho a ha
    have bd := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      ((K.continuous_sndLaw.tendsto _).comp hΛ) hv
    refine (measure_mono (singleton_subset_iff.mpr hmV)).trans (bd.trans ?_)
    refine liminf_le_of_frequently_le (Eventually.frequently (.of_forall fun n => ?_))
    simp only [Function.comp_apply, K.sndLaw]
    rw [map_map measurable_snd (hm (φ n)),
      ProbabilityMeasure.map_apply' _ (measurable_snd.comp (hm (φ n))).aemeasurable hv.measurableSet]
    exact h (φ n)

end Attainment
end Classical

open scoped OnePoint

variable [MeasurableSpace E] [BorelSpace E]
    {ι : Type} {l : Filter ι}
    {h : ι → ℝ} {ψ : ι → State E} {μ : ProbabilityMeasure (E × E)}
    {τ : ι → ℝ} {Λ : ProbabilityMeasure (K E)}

/-! ## Directional coupling -/

section Chain
omit [MeasurableSpace E] [BorelSpace E]

variable {s : Side} {z : E × E} {k : K E}

private lemma comparison (h : LongEdge S s z k) (hm : Matches S s z k) :
    S.Comparison s z k := by
  refine ⟨fun hy hv _ hr => h.segment hy hv hr, hm, h.chain, fun hz => h.comparison hz rfl, ?_⟩
  rintro hz (hr | ⟨ho, hr⟩)
  · exact h.regular hz rfl hr
  -- If powers are ordered and scaled position is regular, combine
  -- kinetic energy matching with the virial bound to force equality.
  obtain ⟨p, hp, e⟩ := hm hz.1 hr
  obtain ⟨y, hy, hyp⟩ := h.chain p hp
  obtain ⟨a, ha, hay⟩ := h.comparison hz rfl y hy
  have hl := S.complete_of_finite s hz ha
  have hpa : ‖p‖ ≤ ‖a‖ :=
    le_of_sq_le_sq ((div_le_div_iff_of_pos_right zero_lt_two).mp
      (e.trans_le (System.energy_le ho s hl ha))) (norm_nonneg _)
  have ya := (hay.eq (hyp.norm_le.trans hpa)).symm
  have py := (hyp.eq (hpa.trans hay.norm_le)).symm
  rw [hy, hp, ha, py, ya]
  exact ⟨rfl, rfl⟩

end Chain

private theorem coupled (hi : Initial l h ψ μ) (s : Side)
    (ht : Tendsto τ l atTop)
    (hΛ : MapClusterPt Λ l (fun i => S.scaled (h i) (ψ i) s (τ i))) :
    S.Coupled s μ Λ := by
  obtain ⟨u, hu, hΛ⟩ := mapClusterPt_iff_ultrafilter.mp hΛ
  obtain ⟨p, hμ, hΛ, hc⟩ := S.longBridge (restrict_initial hi hu) s (ht.mono_left hu) hΛ
  exact ⟨p, hμ, hΛ, hc.mono fun _ h => comparison h.1 h.2⟩

variable {s : Side}

/-- Transfer an upward-set bound from the asymptotic velocity distribution
to the quantum limit. If that distribution equals the first marginal (as
in attainment), we have equality also in the inequality. -/
public theorem System.Coupled.transfer (hc : S.Coupled s μ Λ)
    {U : Set (OnePoint E)} (hm : MeasurableSet U)
    (h₀ : OnePoint.some (0 : E) ∉ U)
    (hu : ∀ ⦃x y⦄, Averaged S x y → x ∈ U → y ∈ U) :
    μ.toMeasure (S.asymptotic s ⁻¹' U) ≤ (K.fstLaw Λ).toMeasure U ∧
    (K.fstLaw Λ).toMeasure U = Λ.toMeasure (U ×ˢ (signed s ⁻¹' U)) := by
  obtain ⟨p, hμ, hΛ, hc⟩ := hc
  rw [K.fstLaw, ProbabilityMeasure.map_apply' _ measurable_fst.aemeasurable hm, ← hμ, ← hΛ,
    Measure.map_apply measurable_fst (hm.preimage (S.measurable_asymptotic s)),
    Measure.map_apply measurable_snd (hm.preimage measurable_fst),
    Measure.map_apply measurable_snd (hm.prod (hm.preimage (signed s).measurable))]
  constructor
  · apply measure_mono_ae
    filter_upwards [hc] with q hq
    intro (ha : S.asymptotic s q.1 ∈ U)
    by_cases h : q.1 ∈ S.omega \ S.collision s
    · exact hu (hq.initial h) ha
    · rw [S.asymptotic_default s h] at ha
      exact (h₀ ha).elim
  · apply measure_congr
    filter_upwards [hc] with q hq
    exact propext ⟨fun h => ⟨h, hu hq.terminal h⟩, fun h => h.1⟩

namespace above

omit [MeasurableSpace E] [BorelSpace E]

variable (B : Poly.Body (Qs S)) (r : ℝ)

public lemma mem_coe (x : E) : OnePoint.some x ∈ above B r ↔ r < B.g x := by
  refine ⟨fun h => h x rfl, fun h y e => ?_⟩
  cases e
  exact h

public lemma mem_scaled {t : ℝ} (ht : 0 ≤ t) (x : E) :
    OnePoint.some ((1 + t)⁻¹ • x) ∈ above B r ↔ (1 + t) * r < B.g x := by
  have hp : 0 < 1 + t := by positivity
  rw [mem_coe, B.smul (by positivity), lt_inv_mul_iff₀ hp]

public lemma zero_notMem (hr : 0 ≤ r) : OnePoint.some (0 : E) ∉ above B r := by
  rw [mem_coe, B.zero]
  exact not_lt.mpr hr

public lemma upward ⦃x y⦄ (h : Averaged S x y) (hx : x ∈ above B r) : y ∈ above B r := by
  intro v hv
  obtain ⟨u, hu, huv⟩ := h v hv
  exact (hx u hu).trans_le (huv.body B)

public lemma infty_mem : ∞ ∈ above B r := by intro _ e; cases e

public lemma isOpen : IsOpen (above B r) := by
  have eq : (OnePoint.some ⁻¹' above B r)ᶜ = {x | B.g x ≤ r} := by
    ext x
    rw [mem_compl_iff, mem_preimage, mem_coe, not_lt]
    rfl
  have cl := isClosed_le B.continuous (continuous_const (y := r))
  rw [OnePoint.isOpen_iff_of_mem (infty_mem B r), eq]
  obtain ⟨d, hd, hB⟩ := B.lower
  refine ⟨cl, (isCompact_closedBall (0 : E) (r / d)).of_isClosed_subset cl ?_⟩
  intro x hx
  rw [mem_closedBall_zero_iff, le_div_iff₀' hd]
  exact (hB x).trans hx

end above

/-! ## Long-time bounds and assembly -/

private lemma infinity (hc : S.Coupled s μ Λ) :
    K.fstLaw Λ {∞} = Λ {K.star} ∧ μ (S.escape s) ≤ Λ {K.star} := by
  have h := hc.transfer (measurableSet_singleton ∞)
    (OnePoint.coe_ne_infty _) (fun _ _ h => h.eq_infty)
  have eq : S.asymptotic s ⁻¹' {∞} = S.escape s := Set.ext fun _ => S.asymptotic_infty s
  have ep : (signed s (E := E)) ⁻¹' {∞} = {∞} :=
    Set.ext fun p => show signed s p = ∞ ↔ p = ∞ by
      rw [← signed_infty s, (signed s).injective.eq_iff, signed_infty]
  rw [eq, ep, singleton_prod_singleton] at h
  rw [← ENNReal.coe_inj, ← ENNReal.coe_le_coe]
  simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact ⟨h.2, h.1.trans h.2.le⟩

private lemma sharp (hh : Tendsto h l (𝓝[>] 0)) (ht : Tendsto τ l atTop)
    (hΛ : Tendsto (fun i => S.scaled (h i) (ψ i) s (τ i)) l (𝓝 Λ)) :
    Tendsto (fun i => S.scaledPos (h i) (ψ i) s (τ i)) l (𝓝 (K.fstLaw Λ)) ∧
    Tendsto (fun i => S.momentum (h i) (ψ i) (s.time (τ i))) l (𝓝 (K.sndLaw Λ)) :=
  Compare.scaled_marginals (a := fun i => 1 + τ i) hh
    ((ht.eventually (eventually_ge_atTop 0)).mono fun _ hi => le_add_of_nonneg_right hi) hΛ

/-- To show several lower bounds it suffices to handle an ultrafilter. -/
private lemma lower {a : ENNReal} {x y z : ι → ENNReal}
    (h : ∀ u : Ultrafilter ι, ↑u ≤ l →
      a ≤ liminf x u ∧ a ≤ liminf y u ∧ a ≤ liminf z u) :
    a ≤ liminf x l ∧ a ≤ liminf y l ∧ a ≤ liminf z l := by
  have key {f : ι → ENNReal} (hf : ∀ u : Ultrafilter ι, ↑u ≤ l → a ≤ liminf f u) :
      a ≤ liminf f l := by
    rw [le_liminf_iff]
    intro b hb
    refine mem_iff_ultrafilter.mpr fun u hu => ?_
    have ha := hf u hu
    rw [le_liminf_iff] at ha
    exact ha b hb
  exact ⟨key fun u hu => (h u hu).1, key fun u hu => (h u hu).2.1, key fun u hu => (h u hu).2.2⟩

public theorem System.longTheory (S : System E) : S.LongTheory where
  lower hi s _ ht _ hΛ := infinity (coupled hi s ht hΛ)
  marginals hh _ _ _ ht _ hΛ := sharp hh ht hΛ
  attain := by
    intro ι l _ h ψ μ hi s hg
    obtain ⟨τ, Λ, ht, hΛ, hf, hs⟩ := achievable hi s hg
    have hf' : K.fstLaw Λ {∞} = μ (S.escape s) := by
      have eq : S.asymptotic s ⁻¹' {∞} = S.escape s := Set.ext fun _ => S.asymptotic_infty s
      rw [hf, ProbabilityMeasure.map_apply _ (S.measurable_asymptotic s).aemeasurable
        (measurableSet_singleton _), eq]
    have hj := (infinity (coupled hi s ht hΛ.mapClusterPt)).1.symm.trans hf'
    refine ⟨τ, Λ, ht, hΛ, hf, hf', hj, fun ho => le_antisymm (hs ho) ?_⟩
    rw [← hj, K.sndLaw, ProbabilityMeasure.map_apply _ measurable_snd.aemeasurable
      (measurableSet_singleton _)]
    exact Λ.apply_mono (singleton_subset_iff.mpr rfl)
  coupling hi s _ ht _ hΛ := coupled hi s ht hΛ
  speed := by
    intro ι l h ψ μ hi s τ ht B r hr U V m
    apply lower
    intro u hu
    -- Choose a limit along u. The coupling gives the bound there;
    -- pass to liminf by openness.
    obtain ⟨Λ, hΛ⟩ : ∃ Λ, Tendsto (fun i => S.scaled (h i) (ψ i) s (τ i)) u (𝓝 Λ) :=
      ⟨_, (u.map (fun i => S.scaled (h i) (ψ i) s (τ i))).le_nhds_lim⟩
    obtain ⟨hx, hp⟩ := sharp (hi.small.mono_left hu) (ht.mono_left hu) hΛ
    have hU : IsOpen U := above.isOpen B r
    have hV : IsOpen V := hU.preimage (signed s).continuous
    obtain ⟨hm, hj⟩ := (coupled hi s ht
      (mapClusterPt_iff_ultrafilter.mpr ⟨u, hu, hΛ⟩)).transfer
      hU.measurableSet (above.zero_notMem B r hr) (above.upward B r)
    have hp' : m ≤ (K.sndLaw Λ).toMeasure V := by
      rw [K.sndLaw, ProbabilityMeasure.map_apply' _ measurable_snd.aemeasurable hV.measurableSet]
      exact (hm.trans hj.le).trans (measure_mono fun _ h => h.2)
    exact ⟨(hm.trans hj.le).trans
        (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hΛ (hU.prod hV)),
      hm.trans (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hx hU),
      hp'.trans (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hp hV)⟩

end OAI.MathematicalPhysics.NewtonianGravity.Five
