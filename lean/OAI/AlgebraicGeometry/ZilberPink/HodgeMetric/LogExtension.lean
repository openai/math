module

import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic
import all OAI.NumberTheory.Transcendence.IteratedPeriods.MonodromyLogarithm
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.TurnLog
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Convergence
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.EulerGauge

/-!
# Logarithmic extension

Using Coefficients.exists_log_form for the critical analytic input.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open MatrixAnalytic
open Filter _root_.Topology
open scoped Real

lemma q_convex {r : ℝ} (hr : 0 < r) :
    Convex ℝ {z : ℂ | ‖Puiseux.q z‖ < r} := by
  rw [show {z | ‖Puiseux.q z‖ < r} =
    {z : ℂ | Real.log r / (-2 * π) < z.im} by
      ext z
      simp only [Set.mem_ofPred_eq]
      rw [Puiseux.norm_q, ← Real.lt_log_iff_exp_lt hr,
        div_lt_iff_of_neg (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos),
        mul_comm]]
  exact convex_halfSpace_gt Complex.imLm.isLinear _

local notation "L" => comap Puiseux.q (𝓝 0)
local notation "d" => (2 * π * Complex.I : ℂ)
local notation "M" => Matrix n n ℂ

private lemma base : ∀ s ∈ L, ∃ U ∈ L, IsOpen U ∧ IsConnected U ∧ U ⊆ s := by
  rintro s ⟨V,hV,hVs⟩
  obtain ⟨r,hr,hV⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨{z | ‖Puiseux.q z‖ < r}, ⟨Metric.ball 0 r,Metric.ball_mem_nhds 0 hr,
    fun _ h => mem_ball_zero_iff.mp h⟩,
    isOpen_lt Puiseux.continuous_q.norm continuous_const,
    (q_convex hr).isConnected ?_, fun z hz => hVs (hV (mem_ball_zero_iff.mpr hz))⟩
  obtain ⟨s,hs,sr⟩ := exists_between hr
  obtain ⟨z,e⟩ := q_surj (Complex.ofReal_ne_zero.mpr hs.ne')
  exact ⟨z,(by simpa [e,abs_of_pos hs] using sr)⟩

open Groups NormedSpace

lemma logForm {A P : ℂ → M} (ha : AnalyticAt ℂ A 0) (hn : IsNilpotent (A 0))
    (hp : ∀ᶠ z in L, IsUnit (P z) ∧ HasDerivAt P (P z * (d • A (Puiseux.q z))) z)
    (T : GL n ℚ) (ht : ∀ᶠ z in L, P (z+1) = T.val.map (algebraMap ℚ ℂ) * P z) :
    let N := (nilLog T).map (algebraMap ℚ ℂ)
    IsNilpotent (nilLog T) ∧ exp N = T.val.map (algebraMap ℚ ℂ) ∧
    ∃ G : ℂ → M, AnalyticAt ℂ G 0 ∧ IsUnit (G 0) ∧ d • (G 0 * A 0) = N * G 0 ∧
      ∀ᶠ z in L, P z = exp (z • N) * G (Puiseux.q z) := by
  obtain ⟨C,G,⟨c,rfl⟩,g0,g,h⟩ :=
    Coefficients.exists_log_form (P := P) (ha.eventually_analyticAt.mono fun _ h => h.differentiableAt)
      (.of_nilpotent hn) base (ℓ := fun z => d * z) («d» := fun _ => d) tendsto_comap
      (hp.mono fun z h => ⟨by simpa using (hasDerivAt_id' z).const_mul d,h⟩)
  let N := c.val * (d • A 0) * c⁻¹.val
  let H w := c.val * G w
  have hN : IsNilpotent N := by
    obtain ⟨k,hk⟩ := hn.smul d
    exact ⟨k,by rw [Units.conj_pow,hk,mul_zero,zero_mul]⟩
  have raw : ∀ᶠ z in L, P z = exp (z • N) * H (Puiseux.q z) := by
    filter_upwards [h] with z hz
    open scoped Matrix.Norms.Operator in
      rw [hz,show z • N = c.val * ((d*z) • A 0) * c⁻¹.val by
        rw [mul_comm d, mul_smul, Matrix.mul_smul, Matrix.smul_mul],
        Matrix.exp_units_conj]
    simp [H,mul_assoc,Puiseux.q]
  have ne : NeBot L :=
    Filter.neBot_iff.mpr (fun e => by
      obtain ⟨_,_,_,⟨⟨z,hz⟩,_⟩,h⟩ := base ∅ (by rw [e]; trivial)
      exact h hz)
  have em : Tendsto (· + 1) L L :=
    tendsto_comap_iff.mpr (by simpa [Function.comp_def] using
      (tendsto_comap : Tendsto Puiseux.q L (𝓝 0)))
  have ex : exp N = T.val.map (algebraMap ℚ ℂ) := by
    obtain ⟨z,⟨u,-⟩,t,r,s⟩ := (hp.and (ht.and (raw.and (em.eventually raw)))).exists
    apply u.mul_right_cancel
    rw [← t,s,r,Puiseux.q_add_one,add_comm,add_smul,one_smul,Matrix.exp_add_of_commute,mul_assoc]
    exact (Commute.refl N).smul_right _
  have eq : (nilLog T).map (algebraMap ℚ ℂ) = N := by
    have f : GeneralLinearGroup.map (algebraMap ℚ ℂ) T = nilExp N :=
      Units.ext (ex.symm.trans (OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy.exp_eq_nil hN))
    rw [← nilLog_map,f,nilLog_nilExp hN]
  dsimp only
  rw [eq]
  refine ⟨?_,ex,H,?_,by simp [H,g0],?_,raw⟩
  · obtain ⟨k,hk⟩ := hN
    refine ⟨k,Matrix.map_injective (algebraMap ℚ ℂ).injective ?_⟩
    beta_reduce
    rw [Matrix.map_pow,eq,hk,Matrix.map_zero _ (map_zero _)]
  · exact analyticAt_const.matrix_mul (Complex.analyticAt_iff_eventually_differentiableAt.mpr
        (g.mono fun _ h => h.1))
  · simp [H,g0,N]

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
