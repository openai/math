module
-- `L_eq_riemannZeta` identifies the Euler product with ζ(1 + z) for Re z > 0.
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Realizes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.AtomicLog
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.Complex.AbsMax


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter MeasureTheory Real Metric Topology InnerProductSpace

namespace BSD.P5

open P3.Potential Common Chart

variable {P : ℂ → ℝ}

open Polynomial in
theorem L_eq_riemannZeta {E : Euler Nat.Primes}
    (h : ∀ p : Nat.Primes, E p = X - C ((p.val : ℂ)⁻¹))
    {z : ℂ} (hz : 0 < z.re) : E.L z = riemannZeta (1 + z) := by
  rw [← riemannZeta_eulerProduct_tprod (by simpa using hz)]
  apply tprod_congr; intro p
  have hp : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  rw [Euler.D, Euler.q_natPrime, h, Euler.reverse_X_sub_C, eval_sub, eval_one, eval_mul, eval_C, eval_X,
    neg_add, Complex.cpow_add _ _ hp, Complex.cpow_neg_one]


lemma Realizes.continue_right {F L : ℂ → ℂ} {τ σ : ℝ}
    (hp : Realizes P L σ) (hτσ : τ ≤ σ)
    (hF : AnalyticOnNhd ℂ F {z | τ < z.re})
    (hne : ∀ z, τ < z.re → F z ≠ 0) (he : EqOn F L {z : ℂ | σ < z.re}) :
    Realizes P F τ := by
  refine ⟨hp.atomic, ?_, hF, hne⟩
  have hat : AtomicOn (fun z => log ‖F z‖) {z | τ < z.re} :=
    atomicOn_log_norm (fun z hz => (hF z hz).meromorphicAt)
  refine (hp.atomic.mono (subset_univ _)).identity hat (isOpen_half _)
    (isPathConnected_half _).isConnected.isPreconnected (isOpen_half σ) ?_
    (hp.transfer he.symm).matches_log
  obtain ⟨z, hz⟩ := (isPathConnected_half σ).nonempty
  exact ⟨z, hτσ.trans_lt hz, hz⟩

/-- If there is a zero-free continuation to Re z > 0, it has the predicted form
at the center. Return the analytic unit as one function. -/
lemma Realizes.unit {F L : ℂ → ℂ} {σ : ℝ} {r : ℕ}
    (hp : Realizes P L σ) (hσ : 0 ≤ σ)
    (hr : residue P 0 = r)
    (hF : AnalyticOnNhd ℂ F {z | 0 < z.re})
    (hne : ∀ z, 0 < z.re → F z ≠ 0) (he : EqOn F L {z : ℂ | σ < z.re}) :
    ∃ u : ℂ → ℂ, (∀ z, 0 < z.re ∨ z = 0 → AnalyticAt ℂ u z ∧ u z ≠ 0) ∧
      (∀ z, 0 < z.re → F z = z ^ r * u z) ∧ log ‖u 0‖ = regular P 0 := by
  have hfull := hp.continue_right hσ hF hne he
  have hh := (hp.atomic.at_point 0).harmonic_regular_sub
  rw [hr] at hh
  obtain ⟨R, hR, hb⟩ := Metric.mem_nhds_iff.mp hh.eventually
  obtain ⟨H, hH, heH⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (fun z hz => hb hz)
  let U := {z : ℂ | 0 < z.re} ∩ ball 0 R
  let f (z : ℂ) := F z / z ^ r
  let g (z : ℂ) := f z / Complex.exp (H z)
  have hzpow {z : ℂ} (hz : 0 < z.re) : z ^ r ≠ 0 :=
    pow_ne_zero _ (Complex.ne_zero_of_re_pos hz)
  have hf : AnalyticOnNhd ℂ f {z | 0 < z.re} :=
    fun z hz => (hF z hz).div (analyticAt_id.pow _) (hzpow hz)
  have hfne {z : ℂ} (hz : 0 < z.re) : f z ≠ 0 := div_ne_zero (hne z hz) (hzpow hz)
  have hg : AnalyticOnNhd ℂ g U :=
    fun z hz => (hf z hz.1).div (hH z hz.2).cexp (Complex.exp_ne_zero _)
  have normg (z) (hz : z ∈ U) : ‖g z‖ = 1 := by
    dsimp only [g]
    rw [norm_div, Complex.norm_exp, div_eq_one_iff_eq (exp_ne_zero _)]
    apply log_injOn_pos (norm_pos_iff.mpr (hfne hz.1)) (exp_pos _)
    dsimp only [f]
    have heq : (H z).re = _ := heH hz.2
    dsimp only at heq
    rw [norm_div, log_div (norm_ne_zero_iff.mpr (hne z hz.1))
      (norm_ne_zero_iff.mpr (hzpow hz.1)), norm_pow, log_pow, log_exp, heq,
      hfull.regular_eq hz.1, sub_zero]
  let x := ((R/2 : ℝ) : ℂ)
  have hx : x ∈ U := by
    refine ⟨show 0 < R/2 by positivity, ?_⟩
    rw [mem_ball, dist_zero_right, Complex.norm_real, norm_of_nonneg (by positivity)]
    linarith
  have hm : IsMaxOn (norm ∘ g) U x := fun z hz => le_of_eq ((normg z hz).trans (normg x hx).symm)
  have hpc : IsPreconnected U :=
    ((convex_halfSpace_gt Complex.reLm.isLinear 0).inter (convex_ball _ _)).isPreconnected
  have hc := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hpc
    ((isOpen_half _).inter isOpen_ball) hg.differentiableOn hx hm
  let u (z : ℂ) := if 0 < z.re then f z else g x * Complex.exp (H z)
  have hu {z} (hz : z ∈ ball 0 R) : u z = g x * Complex.exp (H z) := by
    by_cases hr : 0 < z.re
    · rw [show u z = f z from _root_.ite_eq_left hr]
      exact (div_eq_iff (Complex.exp_ne_zero _)).mp (hc ⟨hr, hz⟩)
    · exact _root_.ite_eq_right hr
  have hu0 := hu (mem_ball_self hR)
  refine ⟨u, ?_, ?_, ?_⟩
  · rintro z (hz|rfl)
    · refine ⟨(hf z hz).congr ?_, ?_⟩
      · filter_upwards [(isOpen_half _).eventually_mem hz] with w hw
        exact (_root_.ite_eq_left hw).symm
      · simpa only [u, _root_.ite_eq_left hz] using hfne hz
    · refine ⟨(analyticAt_const.mul (f := fun _ => g x) (hH 0 (mem_ball_self hR)).cexp).congr ?_, ?_⟩
      · filter_upwards [ball_mem_nhds _ hR] with z hz
        exact (hu hz).symm
      · rw [hu0]
        exact mul_ne_zero (norm_pos_iff.mp (by rw [normg _ hx]; norm_num)) (Complex.exp_ne_zero _)
  · intro z hz
    rw [show u z = f z from _root_.ite_eq_left hz, mul_div_cancel₀ _ (hzpow hz)]
  · rw [hu0, norm_mul, normg _ hx, one_mul, Complex.norm_exp, log_exp]
    simpa using heH (mem_ball_self hR)

end BSD.P5

end OAI.NumberTheory.BirchSwinnertonDyer
