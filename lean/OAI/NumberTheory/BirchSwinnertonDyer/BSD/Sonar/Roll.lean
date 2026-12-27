module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Test
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Window averages lift continuously
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

/-- Average in a unit window from a phase. -/
def roll (g : C(Ω,ℝ)) : C(Ω,ℝ) where
  toFun w := ∫ t, g (w * phase t) ∂tile 0
  continuous_toFun := by
    simp_rw [← integral_tile]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    fun_prop

lemma roll_mean (g : C(Ω,ℝ)) : (∫ w, roll g w ∂μ) = ∫ w, g w ∂μ := by
  change ∫ w, ∫ t, g (w * phase t) ∂tile 0 ∂μ = _
  rw [integral_integral_swap]
  · simp_rw [integral_mul_right_eq_self]
    simp
  · refine (integrable_const ‖g‖).mono' ?_ (.of_forall fun _ => g.norm_coe_le_norm _)
    apply Continuous.aestronglyMeasurable
    unfold Function.uncurry
    fun_prop

lemma roll_phase (g : C(Ω,ℝ)) (a : ℝ) :
    roll g (phase a) = ∫ t, g (phase t) ∂tile a := by
  change (∫ t, g (phase a * phase t) ∂tile 0) = _
  simp_rw [← phase_add, ← integral_tile]
  simpa using intervalIntegral.integral_comp_add_left (fun t => g (phase t)) a (a := 0) (b := 0+1)

lemma tile_cont {g : ℝ → ℝ} (hg : Continuous g) (a : ℝ) : Integrable g (tile a) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : a ≤ a+1)).mp (hg.intervalIntegrable ..)

private lemma mean_dist (f g : C(Ω,ℝ)) :
    dist (∫ w, f w ∂μ) (∫ w, g w ∂μ) ≤ dist f g := by
  rw [dist_eq_norm,
    ← integral_sub (integrable_phase f.continuous) (integrable_phase g.continuous)]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := fun w => f w - g w)
    (.of_forall (fun w => (dist_eq_norm ..).ge.trans
      (ContinuousMap.dist_apply_le_dist (f := f) (g := g) w)))

/-- Unit-window averages are continuous functions of the starting phase. -/
lemma ReadsAt.window {E : Type} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E]
    {x : ℝ → E} {z : Ω → E} (h : ReadsAt ⊤ x z) {φ : E → ℝ} (k : Probe φ) :
    (∀ a, Integrable (fun t => φ (x t)) (tile a)) ∧
    ∃ f : Ω → ℝ, Continuous f ∧ (∀ a, f (phase a) = ∫ t, φ (x t) ∂tile a) ∧
      (∫ w, f w ∂μ) = ∫ w, φ (z w) ∂μ := by
  obtain ⟨d,-,hd,td⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose g hg hz hx using fun n => h.test k (hd n)
  simp only [eventually_top] at hx
  have i (n a) : Integrable (fun t => g n (phase t)) (tile a) :=
    tile_cont ((hg n).comp continuous_phase) a
  have ix (a) : Integrable (fun t => φ (x t)) (tile a) := by
    simpa [← Pi.sub_def] using (hx 0 a).int.add (i 0 a)
  let F (n : ℕ) := roll ⟨g n,hg n⟩
  have bd (a n) : dist (F n (phase a)) (∫ t, φ (x t) ∂tile a) ≤ d n := by
    unfold F
    rw [roll_phase, dist_comm, dist_eq_norm]
    change ‖(∫ t, φ (x t) ∂tile a) - ∫ t, g n (phase t) ∂tile a‖ ≤ _
    rw [← integral_sub (ix a) (i n a)]
    exact (hx n a).bound
  have c : CauchySeq F := by
    refine Metric.cauchySeq_iff.mpr (fun ε hε => ?_)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (td.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N, fun m hm n hn => ?_⟩
    have de : d m + d n < ε := by linarith [hN _ hm, hN _ hn]
    refine lt_of_le_of_lt ((ContinuousMap.dist_le (add_nonneg (hd m).le (hd n).le)).mpr ?_) de
    intro w
    refine denseRange_phase.induction_on w (isClosed_le (by fun_prop) continuous_const) (fun a => ?_)
    exact (dist_triangle_right ..).trans (add_le_add (bd a m) (bd a n))
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨ix,f,f.continuous,?_,?_⟩
  · intro a
    refine tendsto_nhds_unique (hf.eval tendsto_const_nhds) ?_
    exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (bd a) td)
  · have e : Tendsto (fun n => ∫ w, F n w ∂μ) atTop (𝓝 (∫ w, f w ∂μ)) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
        (fun n => mean_dist (F n) f) (tendsto_iff_dist_tendsto_zero.mp hf))
    refine tendsto_nhds_unique e (tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) td))
    unfold F
    rw [roll_mean, dist_comm, dist_eq_norm]
    change ‖(∫ w, φ (z w) ∂μ) - ∫ w, g n w ∂μ‖ ≤ _
    rw [← integral_sub (h.integrable k) (integrable_phase (hg n))]
    exact (hz n).bound

/-- Local moment estimates on continuous phase sums transfer to Haar. -/
lemma pays_phase {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E]
    {g : Ω → E} (hg : Continuous g) {p : ℕ} {C : ℝ}
    (h : ∀ a, Pays (tile a) p (fun t => g (phase t)) C) :
    Pays μ p g C := by
  let f : C(Ω,ℝ) := ⟨fun w => ‖g w‖^p, by fun_prop⟩
  refine pays_of_moment (h 0).pos (h 0).nonneg hg.aestronglyMeasurable
    (integrable_phase f.continuous) ?_
  change (∫ w, f w ∂μ) ≤ _
  rw [← roll_mean]
  have k (w) : roll f w ≤ C^p := by
    refine denseRange_phase.induction_on w (isClosed_le (roll f).continuous continuous_const) (fun a => ?_)
    rw [roll_phase]
    exact (h a).moment
  simpa using integral_mono (integrable_phase (roll f).continuous) (integrable_const (C^p)) k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
