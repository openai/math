module

public import Mathlib.Topology.Algebra.Polynomial
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Lead
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries

/-!
# Analytic properties of ghost components

Ghosts give coefficients of the logarithm near zero. On any disc
where their series converges we have the exponentiation formula.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PolyFrac

open Filter Topology Complex OAI.NumberTheory.Transcendence PowerSeries

variable (L : PolyFrac ℂ)

lemma eval_zero : L.eval 0 = 1 := by rw [eval,L.num0,L.den0,div_one]
lemma den_ne : L.den.eval 0 ≠ 0 := L.den0 ▸ one_ne_zero

lemma poly (p : Polynomial ℂ) (x : ℂ) : AnalyticAt ℂ (fun z => p.eval z) x := by
  simpa using (analyticAt_id (z := x)).aeval_polynomial p

lemma analyticAt_eval : AnalyticAt ℂ L.eval 0 :=
  (poly L.num _).div (poly L.den _) L.den_ne

lemma taylor_eval : taylorSeries 0 L.eval = L.series := by
  rw [eq_series, ← taylorSeries_zero_polynomial,
    ← taylorSeries_mul L.analyticAt_eval (poly L.den _), ← taylorSeries_zero_polynomial]
  apply taylorSeries_congr
  filter_upwards [(poly L.den 0).continuousAt.eventually_ne L.den_ne] with z hz
  exact div_mul_cancel₀ _ hz


lemma eventually_hasSum_log :
    ∀ᶠ z in 𝓝 (0:ℂ), HasSum (fun n => (L.ghost n / n) * z ^ n) (log (L.eval z)) := by
  have h0 : L.eval 0 ∈ slitPlane := L.eval_zero ▸ one_mem_slitPlane
  let f := fun z => log (L.eval z)
  have hf : AnalyticAt ℂ f 0 := L.analyticAt_eval.clog h0
  have h : (PowerSeries.derivative (R := ℂ)) (taylorSeries 0 f) = L.logDer := by
    apply L.series_unit.mul_right_cancel
    rw [logDer_mul_series,← L.taylor_eval,← taylorSeries_deriv,← taylorSeries_deriv,
      ← taylorSeries_mul hf.deriv L.analyticAt_eval]
    apply taylorSeries_congr
    filter_upwards [L.analyticAt_eval.eventually_analyticAt,
      L.analyticAt_eval.continuousAt (isOpen_slitPlane.mem_nhds h0)] with z k hz
    rw [Pi.mul_apply, show deriv f z = _ from (k.differentiableAt.hasDerivAt.clog hz).deriv,
      div_mul_cancel₀ _ (slitPlane_ne_zero hz)]
  have hcoeff (n : ℕ) : L.ghost n / n = coeff n (taylorSeries 0 f) := by
    cases n with
    | zero => simp [f,L.eval_zero]
    | succ n => rw [ghost_succ, ← h, coeff_derivative, ← Nat.cast_succ,
        mul_div_cancel_right₀ _ (by exact_mod_cast Nat.succ_ne_zero n)]
  simpa only [sub_zero, hcoeff] using eventually_hasSum_taylorSeries hf


theorem exp_sum_eq {r : ℝ}
    (h : ∀ z : ℂ, ‖z‖ < r → Summable fun n => (L.ghost n / n) * z ^ n)
    (z : ℂ) (hz : ‖z‖ < r) :
    L.den.eval z * exp (∑' n, (L.ghost n / n) * z ^ n) = L.num.eval z := by
  let g := fun z => ∑' n, (L.ghost n / n) * z ^ n
  have h0 : (0:ℂ) ∈ Metric.ball (0:ℂ) r :=
    Metric.mem_ball_self ((norm_nonneg _).trans_lt hz)
  have hg : AnalyticOnNhd ℂ g (Metric.ball 0 r) := by
    apply analyticOnNhd_ball_of_hasSum (a := fun n => L.ghost n / n)
    intro w hw
    rw [Metric.mem_ball,dist_zero_right] at hw
    simpa only [sub_zero] using (h w hw).hasSum
  have p (P : Polynomial ℂ) : AnalyticOnNhd ℂ (fun z => Polynomial.eval z P) (Metric.ball 0 r) :=
    fun x _ => poly P x
  refine ((p L.den).mul hg.cexp).eqOn_of_preconnected_of_eventuallyEq
    (p L.num) (convex_ball ..).isPreconnected h0 ?_ (Metric.mem_ball.mpr (by simpa using hz))
  filter_upwards [L.eventually_hasSum_log, (poly L.den 0).continuousAt.eventually_ne L.den_ne,
    L.analyticAt_eval.continuousAt.eventually_ne (L.eval_zero ▸ one_ne_zero)] with w h hw hw'
  have hg : g w = _ := h.tsum_eq
  rw [hg, exp_log hw', eval, mul_div_cancel₀ _ hw]


lemma summable_of_bounded_ghost {C : ℝ} (h : ∀ n, ‖L.ghost n‖ ≤ C)
    (z : ℂ) (hz : ‖z‖ < 1) :
    Summable fun n => (L.ghost n / n) * z ^ n := by
  refine ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left C).of_norm_bounded fun n => ?_
  rw [norm_mul,norm_div,norm_pow,norm_natCast]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rcases n with (_ | n)
  · simpa using h 0
  · exact (div_le_self (norm_nonneg _) (by push_cast; linarith)).trans (h _)

lemma eval_nonneg_of_bounded_ghost (F : PolyFrac ℝ) {C : ℝ} (h : ∀ n, ‖F.ghost n‖ ≤ C)
    (x : ℝ) (hx : ‖x‖ < 1) : 0 ≤ F.eval x := by
  let M := F.map ofRealHom
  have hb (n) : ‖M.ghost n‖ ≤ C := by simpa [M,ghost_map] using h n
  let s := ∑' n, (F.ghost n / n) * x ^ n
  have hs : F.den.eval x * Real.exp s = F.num.eval x := by
    apply ofReal_injective
    have := M.exp_sum_eq (M.summable_of_bounded_ghost hb) (ofRealHom x) (by simpa using hx)
    simp only [M, den_map,num_map,Polynomial.eval_map_apply] at this
    simpa [s, ofReal_mul, ofReal_exp, ofReal_tsum, ghost_map] using this
  rw [eval, ← hs]
  rcases eq_or_ne (F.den.eval x) 0 with e|e
  · simp [e]
  · rw [mul_div_cancel_left₀ _ e]
    positivity


open Polynomial in
lemma IsLead.tendsto {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalDivisionRing K]
    {F : PolyFrac K} {r : ℤ} {a : K} (hr : F.IsLead r a) :
    Tendsto (fun z => F.eval z / (1-z)^r) (𝓝[≠] 1) (𝓝 a) := by
  obtain ⟨m,n,P,Q,e,f,-,k,rfl,rfl⟩ := hr
  refine Tendsto.congr' ?_ ((P.continuous.continuousAt.div Q.continuous.continuousAt k).tendsto.mono_left
    nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  rw [eval, e, f]
  simp only [eval_mul,eval_pow,eval_sub,eval_one,eval_X,zpow_sub₀ hz',zpow_natCast]
  rw [mul_div_mul_comm, mul_div_cancel_left₀ _ (div_ne_zero (pow_ne_zero _ hz') (pow_ne_zero _ hz'))]
  rfl

lemma IsLead.pos {F : PolyFrac ℝ} {r : ℤ} {a : ℝ} (hr : F.IsLead r a)
    {C : ℝ} (h : ∀ n, ‖F.ghost n‖ ≤ C) : 0 < a := by
  refine lt_of_le_of_ne (ge_of_tendsto (hr.tendsto.mono_left (nhdsLT_le_nhdsNE _)) ?_) hr.ne.symm
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  have hx' : ‖x‖ < 1 := by rw [Real.norm_of_nonneg hx.1.le]; exact hx.2
  exact div_nonneg (F.eval_nonneg_of_bounded_ghost h x hx')
    (zpow_nonneg (sub_nonneg.mpr hx.2.le) _)


lemma IsLead.pos_rat {F : PolyFrac ℚ} {r : ℤ} {a : ℚ} (hr : F.IsLead r a)
    {C : ℝ} (h : ∀ n, ‖F.ghost n‖ ≤ C) : 0 < a := by
  suffices 0 < (a : ℝ) by exact_mod_cast this
  apply (hr.map (Rat.castHom ℝ)).pos (C := C)
  intro n
  simpa [ghost_map] using h n

lemma lead_of_nonzero {K : Type*} [Field K] (F : PolyFrac K)
    (h : F.eval 1 ≠ 0) : F.IsLead 0 (F.eval 1) := by
  obtain ⟨hn,hd⟩ := div_ne_zero_iff.mp h
  exact ⟨0,0,F.num,F.den,by simp,by simp,hn,hd,rfl,rfl⟩

lemma IsLead.pos_rat_mul {F : PolyFrac ℚ} {r : ℤ} {a : ℚ} (hr : F.IsLead r a)
    (G : PolyFrac ℚ) (hG : 0 < G.eval 1) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ n, 0 < n → ‖F.ghost n + G.ghost n‖ ≤ C) : 0 < a := by
  suffices 0 < a * G.eval 1 from pos_of_mul_pos_left this hG.le
  apply (hr.mul (G.lead_of_nonzero hG.ne')).pos_rat (C:=C)
  rintro (_ | n)
  · simpa
  · rw [ghost_mul]
    exact h _ (Nat.succ_pos _)

end OAI.AlgebraicGeometry.FunctionFieldBSD.PolyFrac
