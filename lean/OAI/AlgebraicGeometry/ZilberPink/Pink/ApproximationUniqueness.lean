module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RealApproximation
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# A uniqueness property
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RealApproximation

variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

lemma identity (c : V →ₗ⋆[ℂ] V) (h : Function.Involutive c)
    {f : V → E} (a : AnalyticAt ℂ f 0)
    (z : ∀ᶠ x in 𝓝 0, x ∈ fix c → f x = 0) :
    ∀ᶠ x in 𝓝 0, f x = 0 := by
  let r := re c
  let j (x) := r (-Complex.I • x)
  obtain ⟨ε,p,n⟩ := Metric.eventually_nhds_iff.mp (a.eventually_analyticAt.and z)
  have b := Metric.ball_mem_nhds (0 : V) (half_pos p)
  have tr : Tendsto r (𝓝 0) (𝓝 0) := by
    simpa using r.continuous_of_finiteDimensional.tendsto 0
  have tj : Tendsto j (𝓝 0) (𝓝 0) := tr.comp (by
    simpa only [smul_zero,id_eq] using (continuous_id.tendsto (0 : V)).const_smul (-Complex.I))
  filter_upwards [tr.eventually b,tj.eventually b] with x hx hy
  rw [← re_split c x]
  let l (t : ℂ) := r x + t • j x
  let D := Metric.closedBall (0 : ℂ) 1
  have d {t : ℂ} (ht : t ∈ D) : dist (l t) 0 < ε := by
    have ht' : ‖t‖ ≤ 1 := by simpa [D] using ht
    have hx' : ‖r x‖ < ε/2 := by simpa using hx
    have hy' : ‖j x‖ < ε/2 := by simpa using hy
    rw [dist_zero_right]
    calc
      _ ≤ _ := norm_add_le _ _
      _ < ε/2 + ε/2 := add_lt_add hx' (by
        rw [norm_smul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht') hy')
      _ = ε := add_halves _
  have g : AnalyticOnNhd ℂ (f ∘ l) D :=
    fun _ ht => (n (d ht)).1.comp (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  refine g.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_closedBall _ _).isPreconnected (show (0:ℂ) ∈ D by simp [D]) ?_
    (show Complex.I ∈ D by simp [D])
  have t : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (show Tendsto Complex.ofReal (𝓝 0) (𝓝 0) by
        simpa using Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  intro w
  have d0 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ D :=
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds _ zero_lt_one)
  obtain ⟨t,ht,w'⟩ := (t.eventually (d0.and w)).exists
  refine w' ((n (d ht)).2 ?_)
  unfold l; rw [complex_smul]
  exact add_mem (re_mem _ h _) ((fix c).smul_mem _ (re_mem _ h _))

open scoped RealApproximation Matrix.Norms.Operator

lemma fog {G : QGrp} {f : G.lie → E} (a : AnalyticAt ℂ f 0)
    (z : ∀ᶠ x in 𝓝 0, G.ex x ∈ G.pts ℚ → f x = 0) :
    ∀ᶠ x in 𝓝 0, f x = 0 := by
  apply identity G.lieCc G.lieCc_invol a
  have p : ∀ᶠ g in 𝓝 1, g ∈ G.pts ℚ → f (G.ln g) = 0 := by
    filter_upwards [G.ex_ln,G.tendsto_ln.eventually z] with g h h'
    rwa [h] at h'
  have c : ∀ᶠ g in 𝓝 1, ContinuousAt (f ∘ G.ln) g := by
    have t : Tendsto G.mat (𝓝 1) (𝓝 1) := G.continuous_mat.tendsto _
    filter_upwards [G.tendsto_ln.eventually a.eventually_analyticAt,
      t.eventually G.analytic_lnM.eventually_analyticAt] with g h k
    exact h.continuousAt.comp (k.continuousAt.comp G.continuous_mat.continuousAt)
  filter_upwards [G.ln_ex,G.tendsto_ex.eventually c,
    G.tendsto_ex.eventually (eventually_eventually_nhds.mpr p)] with x h k p hx
  rw [← h]
  exact isClosed_singleton.mem_of_frequently_of_tendsto
    ((mem_closure_iff_frequently.mp (G.mist_warm (G.steam_clear.heated.ex hx))).mp p) k.tendsto
