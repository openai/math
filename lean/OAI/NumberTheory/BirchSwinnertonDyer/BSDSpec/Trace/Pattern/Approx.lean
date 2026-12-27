module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Seq
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sandwich for a continuity set

Continuous envelopes for the limiting measure, approximated from a
dense class; smooth cutoffs in the log coordinate. Prepared bounds
for principal terms and pointwise atoms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern

open MeasureTheory Filter Real TopologicalSpace
open scoped Classical Topology ContDiff

def atom (X : ℝ) (ψ : ℝ → ℂ) (n : ℕ) : ℂ :=
  Sums.weight n * ψ (Sums.logAt X n)

section Box

variable {S : Type} [TopologicalSpace S] [MeasurableSpace S]
variable [MetrizableSpace S] [BorelSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
  {η : ℝ}

private lemma upper_envelope (U : Set S) (hη : 0 < η) :
    ∃ g : C(S, ℝ),
      (∀ s, 0 ≤ g s) ∧ (∀ s ∈ U, g s = 1) ∧
      ∫ s, g s ∂μ ≤ μ.real (closure U) + η := by
  let := metrizableSpaceMetric S
  have pos (n : ℕ) : 0 < (1 : ℝ) / (n + 1) := by positivity
  have tend := tendsto_integral_thickenedIndicator_of_isClosed μ
    (isClosed_closure (s := U)) pos tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ := (tend.eventually (gt_mem_nhds
    (lt_add_of_pos_right (μ.real (closure U)) hη))).exists
  let g := thickenedIndicator (pos n) (closure U)
  refine ⟨⟨fun s => g s, by fun_prop⟩, fun s => (g s).coe_nonneg,
    fun s hs => ?_, hn.le⟩
  have : g s = 1 := thickenedIndicator_one _ _ (subset_closure hs)
  exact congrArg (fun r : NNReal => (r : ℝ)) this

variable [CompactSpace S] {P : Set C(S, ℂ)}

private lemma approx (dense : Dense P) (g : S → ℝ) (cont : Continuous g) (hη : 0 < η) :
    ∃ f ∈ P,
      (∀ s, |(f s).re - g s| ≤ η) ∧
      |(∫ s, f s ∂μ).re - ∫ s, g s ∂μ| ≤ η := by
  let G : C(S, ℂ) := ⟨fun s => g s, by fun_prop⟩
  obtain ⟨f, hf, near⟩ := Metric.mem_closure_iff.mp (dense G) η hη
  have bound (s) : ‖f s - G s‖ ≤ η :=
    (f - G).norm_coe_le_norm s |>.trans (by rw [← dist_eq_norm_sub, dist_comm]; exact near.le)
  refine ⟨f, hf, fun s => (Complex.abs_re_le_norm _).trans (bound s), ?_⟩
  have e : (∫ s, G s ∂μ) = (↑(∫ s, g s ∂μ) : ℂ) := integral_complex_ofReal
  rw [← Complex.ofReal_re (∫ s, g s ∂μ), ← e, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [← integral_sub (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simpa using norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun s => f s - G s) (ae_of_all μ bound)

private lemma major (dense : Dense P) {U : Set S} (null : μ (frontier U) = 0)
    (hη : 0 < η) :
    ∃ f ∈ P, (∀ s, 0 ≤ (f s).re) ∧ (∀ s ∈ U, 1 ≤ (f s).re) ∧
      (∫ s, f s ∂μ).re ≤ μ.real U + 4*η := by
  obtain ⟨g, nonneg, one, small⟩ := upper_envelope (μ := μ) U hη
  obtain ⟨f, hf, close, mean⟩ := approx (μ := μ) dense (fun s => g s + η) (by fun_prop) hη
  have le (s) : g s ≤ (f s).re := by linarith [(abs_le.mp (close s)).1]
  refine ⟨f, hf, fun s => (nonneg s).trans (le s),
    fun s hs => (one s hs).ge.trans (le s), ?_⟩
  rw [integral_add (g.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (integrable_const _), integral_const] at mean
  have e : μ.real (closure U) = μ.real U :=
    congrArg ENNReal.toReal (measure_closure_of_null_frontier null)
  rw [e] at small
  simp at mean
  linarith [(abs_le.mp mean).2]

private lemma minor (dense : Dense P) {U : Set S} (null : μ (frontier U) = 0)
    (hη : 0 < η) :
    ∃ f ∈ P, (∀ s, (f s).re ≤ 1-η) ∧ (∀ s ∉ U, (f s).re ≤ 0) ∧
      μ.real U - 4*η ≤ (∫ s, f s ∂μ).re := by
  obtain ⟨g, nonneg, one, small⟩ := upper_envelope (μ := μ) Uᶜ hη
  obtain ⟨f, hf, close, mean⟩ := approx (μ := μ) dense
    (fun s => (1-2*η) - g s) (by fun_prop) hη
  refine ⟨f, hf, fun s => ?_, fun s hs => ?_, ?_⟩
  · linarith [(abs_le.mp (close s)).2, nonneg s]
  · linarith [(abs_le.mp (close s)).2, one s hs]
  rw [integral_sub (integrable_const _)
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_const] at mean
  simp at mean
  have e : μ.real (interior U) = μ.real U :=
    congrArg ENNReal.toReal (measure_interior_of_null_frontier null)
  rw [closure_compl, measureReal_compl isOpen_interior.measurableSet, e,
    probReal_univ] at small
  linarith [(abs_le.mp mean).1]

end Box

private def center : ℝ := log 2 / 2
private def mass (r : ℝ) := exp (center + r) - exp (center - r)

private lemma center_pos : 0 < center :=
  div_pos (log_pos (by norm_num)) (by norm_num)

private lemma mass_center : mass center = 1 := by
  rw [mass, sub_self, show center + center = log 2 by unfold center; ring,
    exp_log (by norm_num), exp_zero]
  norm_num

private lemma mass_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ mass r :=
  sub_nonneg.mpr (exp_le_exp.mpr (by linarith))

private def cut (b : ContDiffBump center) (t : ℝ) : ℂ := ↑(exp t * b t : ℝ)

private lemma cut_spec (b : ContDiffBump center) :
    ContDiff ℝ ∞ (cut b) ∧ HasCompactSupport (cut b) ∧
    ∃ c ∈ Set.Icc (mass b.rIn) (mass b.rOut), ∫ t, cut b t = (c : ℂ) := by
  let g := fun t => exp t * b t
  have cont : ContDiff ℝ ∞ g := contDiff_exp.mul b.contDiff
  have supp : HasCompactSupport g := b.hasCompactSupport.mul_left (f := exp)
  have int : Integrable g := cont.continuous.integrable_of_hasCompactSupport supp
  have mass_eq (r) (hr : 0 < r) :
      mass r = ∫ t, (Metric.closedBall center r).indicator exp t := by
    rw [integral_indicator measurableSet_closedBall, closedBall_eq_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
        (show center - r ≤ center + r by linarith), integral_exp]
    rfl
  have ball_int (r) : Integrable ((Metric.closedBall center r).indicator exp) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (continuous_exp.continuousOn.integrableOn_compact (isCompact_closedBall ..))
  refine ⟨Complex.ofRealCLM.contDiff.comp cont, supp.comp_left Complex.ofReal_zero,
    ∫ t, g t, ⟨?_, ?_⟩, integral_complex_ofReal⟩
  · rw [mass_eq _ b.rIn_pos]
    refine integral_mono (ball_int _) int fun t => ?_
    by_cases h : t ∈ Metric.closedBall center b.rIn
    · simp [h, g, b.one_of_mem_closedBall h]
    · rw [Set.indicator_of_notMem h]
      exact mul_nonneg (exp_pos t).le b.nonneg
  · rw [mass_eq _ b.rOut_pos]
    refine integral_mono int (ball_int _) fun t => ?_
    by_cases h : t ∈ Metric.closedBall center b.rOut
    · rw [Set.indicator_of_mem h]
      exact mul_le_of_le_one_right (exp_pos t).le b.le_one
    · simp [h, g, b.zero_of_le_dist
        (le_of_not_ge (mt Metric.mem_closedBall.mpr h))]

private lemma atom_eq (b : ContDiffBump center) {X : ℝ} (hx : 0 < X) {n : ℕ}
    (hn : 2 ≤ n) (z : ℂ) :
    (atom X (cut b) n * z).re =
    (log n / X) * (b (Sums.logAt X n) * z.re) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have e : exp (Sums.logAt X n) = n / X := exp_log (by positivity)
  rw [atom, cut, e, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  unfold Sums.weight
  field_simp

private lemma in_window {X : ℝ} (hx : 0 < X) {n : ℕ} (hn : 2 ≤ n) :
    Sums.logAt X n ∈ Metric.closedBall center center ↔
      (n : ℝ) ∈ Set.Icc X (2*X) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [closedBall_eq_Icc, sub_self,
    show center + center = log 2 by unfold center; ring,
    Sums.logAt, Set.mem_Icc,
    log_le_log_iff (by positivity) (by norm_num),
    log_nonneg_iff (by positivity),
    le_div_iff₀ hx, div_le_iff₀ hx, one_mul, Set.mem_Icc]

variable {S : Type} [TopologicalSpace S] [MeasurableSpace S]
    [MetrizableSpace S] [BorelSpace S] [CompactSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ]
    {P : Set C(S, ℂ)} {U : Set S} {κ : ℝ}

/-- Product principal term. -/
def principal (μ : Measure S) (f : C(S, ℂ)) (ψ : ℝ → ℂ) : ℂ :=
  (∫ s, f s ∂μ) * ∫ t, ψ t

def target (U : Set S) (X : ℝ) (n : ℕ) (s : S) : ℝ :=
  if (n : ℝ) ∈ Set.Icc X (2*X) ∧ s ∈ U then log X / X else 0

lemma sandwich_upper (dense : Dense P) (null : μ (frontier U) = 0)
    (hk : 0 < κ) :
    ∃ f ∈ P, ∃ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (principal μ f ψ).re ≤ μ.real U + κ ∧
      ∀ᶠ X in atTop, ∀ n : ℕ, 2 ≤ n → ∀ s,
        target U X n s ≤ (atom X ψ n * f s).re := by
  let M := μ.real U
  have cont : Continuous fun η => (M + 4*η)*mass (center+η) := by
    unfold mass; fun_prop
  have ev : ∀ᶠ η in 𝓝[>] (0:ℝ), (M + 4*η)*mass (center+η) < M + κ :=
    (cont.continuousWithinAt).tendsto (gt_mem_nhds (by simpa [mass_center]))
  obtain ⟨η, up, pos⟩ := (ev.and self_mem_nhdsWithin).exists
  change 0 < η at pos
  obtain ⟨f,hf,nonneg,high,mean⟩ := major dense null pos
  let b : ContDiffBump center := ⟨center, center+η, center_pos, by linarith⟩
  obtain ⟨smooth,supp,c,⟨lo,hi⟩,eq⟩ := cut_spec b
  refine ⟨f, hf, cut b, smooth, supp, ?_, ?_⟩
  · rw [principal, eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact (mul_le_mul mean hi ((mass_nonneg b.rIn_pos.le).trans lo)
      (add_nonneg measureReal_nonneg (by positivity))).trans up.le
  filter_upwards [eventually_gt_atTop 1] with X hx n hn s
  have hx0 : 0 < X := by linarith
  have lp : 0 ≤ log (n : ℝ) / X :=
    div_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) hx0.le
  rw [atom_eq _ hx0 hn, target]
  split
  · next good =>
      rw [b.one_of_mem_closedBall ((in_window hx0 hn).mpr good.1), one_mul]
      apply le_trans _ (le_mul_of_one_le_right lp (high s good.2))
      exact div_le_div_of_nonneg_right (log_le_log hx0 good.1.1) hx0.le
  · exact mul_nonneg lp (mul_nonneg b.nonneg (nonneg s))

lemma sandwich_lower (dense : Dense P) (null : μ (frontier U) = 0)
    (hm : 0 < μ.real U) (hk : 0 < κ) :
    ∃ f ∈ P, ∃ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      μ.real U - κ ≤ (principal μ f ψ).re ∧
      ∀ᶠ X in atTop, ∀ n : ℕ, 2 ≤ n → ∀ s,
        (atom X ψ n * f s).re ≤ target U X n s := by
  let M := μ.real U
  change 0 < M at hm
  have cont : Continuous fun η => (M - 4*η)*mass (center-η) := by
    unfold mass; fun_prop
  have ev : ∀ᶠ η in 𝓝[>] (0:ℝ), M - κ < (M - 4*η)*mass (center-η) :=
    (cont.continuousWithinAt).tendsto (lt_mem_nhds (by simpa [mass_center]))
  obtain ⟨η, low, hη⟩ := (ev.and
    (Ioo_mem_nhdsGT (lt_min (lt_min center_pos zero_lt_one)
      (show 0 < M/4 by positivity)))).exists
  obtain ⟨pos, sm⟩ := hη
  obtain ⟨sm', smM⟩ := lt_min_iff.mp sm
  obtain ⟨smR, sm1⟩ := lt_min_iff.mp sm'
  obtain ⟨f,hf,le,neg,mean⟩ := minor dense null pos
  let b : ContDiffBump center := ⟨center-η, center, by linarith, by linarith⟩
  obtain ⟨smooth,supp,c,⟨lo,_⟩,eq⟩ := cut_spec b
  refine ⟨f, hf, cut b, smooth, supp, ?_, ?_⟩
  · rw [principal, eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact low.le.trans (mul_le_mul mean lo (mass_nonneg b.rIn_pos.le)
      ((show 0 ≤ M - 4*η by linarith).trans mean))
  filter_upwards [eventually_gt_atTop 1, tendsto_log_atTop.eventually
    (eventually_ge_atTop (log 2 * (1-η) / η))] with X hx hx' n hn s
  have hx0 : 0 < X := by linarith
  have lp : 0 ≤ log (n : ℝ) / X :=
    div_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) hx0.le
  rw [atom_eq _ hx0 hn, target]
  by_cases win : (n : ℝ) ∈ Set.Icc X (2*X)
  · split
    · calc
        _ ≤ log n / X * (1-η) := by
          apply mul_le_mul_of_nonneg_left _ lp
          exact (mul_le_mul_of_nonneg_left (le s) b.nonneg).trans
            (mul_le_of_le_one_left (by linarith) b.le_one)
        _ ≤ log (2*X) / X * (1-η) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact div_le_div_of_nonneg_right (log_le_log (hx0.trans_le win.1) win.2) hx0.le
        _ ≤ _ := by
          rw [log_mul (by norm_num) hx0.ne', div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ hx0.le
          linarith only [(div_le_iff₀ pos).mp hx']
    · next bad =>
        exact mul_nonpos_of_nonneg_of_nonpos lp
          (mul_nonpos_of_nonneg_of_nonpos b.nonneg (neg s (fun hs => bad ⟨win,hs⟩)))
  · have far : b.rOut ≤ dist (Sums.logAt X n) center :=
      le_of_not_ge (fun h => win ((in_window hx0 hn).mp (Metric.mem_closedBall.mpr h)))
    simp [win, b.zero_of_le_dist far]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern
