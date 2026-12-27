module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Col
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Snow
import Mathlib.Analysis.Complex.Periodic

/-!
# Decay on the test side

The cusp differential is rapid, including uniformly in the tails-cut-off approximants.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology Matrix
open scoped ContDiff ComplexConjugate



open Function.Periodic Sector
open scoped Real

namespace Peaks

variable {D : ℕ} [NeZero D] {K : Label D → ℂ → ℂ} (h : Peaks K)
  (M : Label D)

private lemma disk : ∃ F : ℂ → ℂ, F 0 = 0 ∧
    (∀ q, ‖q‖ < 1 → DifferentiableAt ℂ F q) ∧
    ∀ z : ℂ, 0 < z.im → F (qParam D z) = K M z - h.apex M := by
  let f (z : ℂ) := if 0 < z.im then K M z - h.apex M else 0
  have d : 0 < (D : ℝ) := by exact_mod_cast Nat.pos_of_neZero D
  have fp : Function.Periodic f ((D : ℝ) : ℂ) := by
    intro z
    by_cases hz : 0 < z.im
    · simp [f,hz,h.periodic M hz]
    · simp [f,hz]
  have pos : ∀ᶠ z in comap Complex.im atTop, 0 < z.im :=
    tendsto_comap.eventually (eventually_gt_atTop _)
  have v : Filter.ZeroAtFilter (comap Complex.im atTop) f := by
    have hv := (h.tends M).sub_const (h.apex M)
    rw [sub_self] at hv
    exact hv.congr' (pos.mono fun _ hz => (_root_.ite_eq_left hz).symm)
  have hol (z : ℂ) (hz : 0 < z.im) : DifferentiableAt ℂ f z :=
    ((h.hol M z hz).differentiableAt.sub_const _).congr_of_eventuallyEq
      ((Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)).mono fun _ hy => _root_.ite_eq_left hy)
  refine ⟨_,cuspFunction_zero_of_zero_at_inf d v,fun q hq => ?_,fun z hz =>
    (fp.eq_cuspFunction d.ne' z).trans (_root_.ite_eq_left hz)⟩
  rcases eq_or_ne q 0 with rfl | h0
  · exact fp.differentiableAt_cuspFunction_zero d (pos.mono hol) v.boundedAtFilter
  rw [← qParam_right_inv d.ne' h0]
  apply fp.differentiableAt_cuspFunction d.ne' (hol _ ?_)
  rw [← norm_qParam_lt_iff d, qParam_right_inv d.ne' h0]
  simpa

variable {α : Type*}

private lemma peak (S : Set α) :
    Hasty S (fun _ z => K M z - h.apex M) ∧ Hasty S (fun _ z => deriv (K M) z) := by
  obtain ⟨F,F0,dF,e⟩ := h.disk M
  have d : 0 < (D : ℝ) := by exact_mod_cast Nat.pos_of_neZero D
  let r := Real.exp (-2*π*(3/4)/D)
  let B := Metric.closedBall (0 : ℂ) r
  have zero : (0 : ℂ) ∈ B := Metric.mem_closedBall_self (Real.exp_pos _).le
  have lt : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) d)
  have sm (q) (hq : q ∈ B) : AnalyticAt ℂ F q :=
    DifferentiableOn.analyticAt (s := {q | ‖q‖ < 1})
      (fun q hq => (dF q hq).differentiableWithinAt)
      (continuous_norm.continuousAt (gt_mem_nhds (lt_of_le_of_lt
        (mem_closedBall_zero_iff.mp hq) lt)))
  obtain ⟨C,k⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    (fun q hq => (sm q hq).deriv.continuousAt.continuousWithinAt)
  have hC := (norm_nonneg _).trans (k _ zero)
  have b : 0 < 2*π/D := by positivity
  have inB (z) (hz : z ∈ wide) : qParam D z ∈ B :=
    mem_closedBall_zero_iff.mpr ((norm_qParam_lt_iff d _ _).mpr hz.2).le
  have nq (z : ℂ) : Real.exp (-(2*π / D * z.im)) = ‖qParam D z‖ := by rw [norm_qParam]; ring_nf
  constructor
  · refine Hasty.of_exp b hC (fun _ _ z hz =>
      ((h.hol M z (pos hz)).continuousAt.sub continuousAt_const).continuousWithinAt)
      (fun _ _ z hz => ?_)
    rw [nq, ← e z (pos hz)]
    simpa [F0] using (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le
      (fun q hq => (sm q hq).differentiableAt) k zero (inB z hz)
  · let c : ℂ := 2 * π * Complex.I / ((D : ℝ) : ℂ)
    refine Hasty.of_exp b (mul_nonneg hC (norm_nonneg c)) (fun _ _ z hz =>
      (h.hol M z (pos hz)).deriv.continuousAt.continuousWithinAt) (fun _ _ z hz => ?_)
    have dq : HasDerivAt (qParam D) (qParam D z * c) z := by
      simpa only [mul_one] using!
        (((hasDerivAt_id' z).const_mul _).div_const _).cexp
    have dn := ((sm _ (inB z hz)).differentiableAt.hasDerivAt.comp z dq).add_const (h.apex M)
    have ee : K M =ᶠ[𝓝 z] fun v => (F ∘ qParam D) v + h.apex M :=
      (wide_open.eventually_mem hz).mono fun v hv => by simp [e v (pos hv)]
    rw [nq, (dn.congr_of_eventuallyEq ee).deriv, norm_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_right (k _ (inB z hz)) (by positivity)).trans_eq (by ring)

include h in
lemma hasty (S : Set α) : Hasty S (fun _ z => deriv (K M) z) := (h.peak M S).2

open Real (smoothTransition)

private lemma db : ∃ C : ℝ, ∀ x, ‖deriv smoothTransition x‖ ≤ C := by
  have hs : Continuous (deriv smoothTransition) :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
  obtain ⟨C,k⟩ := (isCompact_Icc (a := 0) (b := 1)).exists_bound_of_continuousOn hs.continuousOn
  have hp := (norm_nonneg _).trans (k _ (Set.left_mem_Icc.mpr zero_le_one))
  refine ⟨C,fun x => ?_⟩
  rcases lt_or_ge x 0 with h|h
  · have e : smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
      (eventually_le_nhds h).mono fun _ hw => Real.smoothTransition.zero_of_nonpos hw
    simpa [e.deriv_eq] using hp
  rcases lt_or_ge 1 x with h'|h'
  · have e : smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
      (eventually_ge_nhds h').mono fun _ hw => Real.smoothTransition.one_of_one_le hw
    simpa [e.deriv_eq] using hp
  exact k _ ⟨h,h'⟩

lemma hasty_firm (v : ℂ) :
    Hasty Set.univ (fun n z => fderiv ℝ (h.firm n M) z v) := by
  let a (n : ℕ) (z : ℂ) := z.im - (n+3)
  let S := (Set.univ : Set ℕ)
  have smooth := Real.smoothTransition.contDiff (n := ⊤)
  have s1 : Puffy S (fun n z => ↑(smoothTransition (a n z))) :=
    Puffy.bounded 1 (fun _ _ => (Complex.continuous_ofReal.comp
      (smooth.continuous.comp (Complex.continuous_im.sub continuous_const))).aestronglyMeasurable)
      (fun _ _ _ _ => by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _)
  have s2 : Puffy S (fun n z => ↑(deriv smoothTransition (a n z))) := by
    obtain ⟨C,k⟩ := db
    exact Puffy.bounded C (fun _ _ => (Complex.continuous_ofReal.comp
      ((smooth.continuous_deriv (by simp)).comp (Complex.continuous_im.sub continuous_const))).aestronglyMeasurable)
      (fun _ _ _ _ => by rw [Complex.norm_real]; exact k _)
  have d := (h.hasty M S).mul (Puffy.const v)
  refine (d.add (((d.mul s1).add (((h.peak M S).1.mul s2).mul
    (Puffy.const v.im))).mul (Puffy.const (-1)))).congr ?_
  intro n _ z hz
  have d1 := (h.hol M z (pos hz)).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have d2 := ((smooth.differentiable (by simp) (a n z)).hasDerivAt.hasFDerivAt).comp z
    (Complex.imCLM.hasFDerivAt.sub_const _)
  rw [((d1.sub (d2.smul (d1.sub_const (h.apex M)))).congr_of_eventuallyEq
    (show h.firm n M =ᶠ[𝓝 z] _ from
      (wide_open.eventually_mem hz).mono fun _ hw => h.firm_eq n M (lt_trans (by norm_num) hw.2))).fderiv]
  simp [a, Complex.real_smul]; ring

end Peaks
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
