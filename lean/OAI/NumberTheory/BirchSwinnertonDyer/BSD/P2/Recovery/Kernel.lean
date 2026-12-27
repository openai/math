module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Decay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Laplace
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery

open MeasureTheory Filter P1
open scoped ContDiff Topology ComplexConjugate

structure Kernel where
  f : ℝ → ℝ
  nonneg : ∀ x, 0 ≤ f x
  smooth : ContDiff ℝ ∞ f
  radius : ℝ
  support : ∀ x, f x ≠ 0 → |x| ≤ radius
  pos : ∀ y : ℝ, ∃ r : ℝ, 0 < r ∧ laplace (fun t ↦ f t) (Complex.I*y) = r

namespace Kernel

def theta (k : Kernel) (y : ℝ) : ℝ := (laplace (fun t ↦ k.f t) (Complex.I*y)).re

lemma lap (k : Kernel) (y : ℝ) : laplace (fun t ↦ k.f t) (Complex.I*y) = k.theta y := by
  obtain ⟨r,_,e⟩ := k.pos y
  rw [theta, e, Complex.ofReal_re]

lemma theta_pos (k : Kernel) (y : ℝ) : 0 < k.theta y := by
  obtain ⟨r,h,e⟩ := k.pos y
  rwa [theta, e, Complex.ofReal_re]

private abbrev S := Set.Icc (1 : ℝ) 2

private lemma posS {s : ℝ} (hs : s ∈ S) : 0 < s := zero_lt_one.trans_le hs.1

private def F (b : ℝ → ℝ) (j : ℕ) (x s : ℝ) : ℝ := b (x/s) / s^j
private def avg (b : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ := ∫ s in S, F b j x s

private lemma cont {b : ℝ → ℝ} (hb : Continuous b) (j : ℕ) {I : Set ℝ} :
    ContinuousOn (Function.uncurry (F b j)) (I ×ˢ S) :=
  (hb.comp_continuousOn (continuousOn_fst.div continuousOn_snd (fun _ h => (posS h.2).ne'))).div
    (continuousOn_snd.pow j) (fun _ h => pow_ne_zero _ (posS h.2).ne')

private lemma integ {b : ℝ → ℝ} (hb : Continuous b) (j : ℕ) (x : ℝ) :
    IntegrableOn (F b j x) S :=
  ((cont hb j (I := Set.univ)).comp ((continuousOn_const (c := x)).prodMk continuousOn_id)
    (fun _ h => ⟨Set.mem_univ _,h⟩)).integrableOn_compact isCompact_Icc

private lemma smooth_avg {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (j : ℕ) :
    ContDiff ℝ ∞ (avg b j) := by
  have hd' {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (deriv b) :=
    (contDiff_succ_iff_deriv (n := ∞) |>.mp (by simpa using hb)).2.2
  have derivAvg (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) (j : ℕ) (x : ℝ) :
      HasDerivAt (avg b j) (avg (deriv b) (j+1) x) x := by
    have hd := (hd' hb).continuous
    obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod isCompact_Icc).exists_bound_of_continuousOn (cont hd (j+1))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.closedBall_mem_nhds x zero_lt_one)
      (.of_forall fun t ↦ (integ hb.continuous j t).aestronglyMeasurable)
      (integ hb.continuous j x) (F' := F (deriv b) (j+1))
      (integ hd (j+1) x).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs t ht ↦ hC (t,s) ⟨ht,hs⟩)
      (integrable_const C) (.of_forall fun s t _ ↦ ?_)).2
    convert (((hb.differentiable (by simp) (t/s)).hasDerivAt.comp t
      ((hasDerivAt_id' t).div_const s)).div_const (s^j)) using 1
    all_goals try rfl
    simp [F,pow_succ,div_eq_mul_inv]
    ring
  rw [contDiff_infty]
  intro n
  induction n generalizing b j with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (derivAvg b hb j x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, show deriv (avg b j) = _ from
      funext fun x => (derivAvg b hb j x).deriv]
    exact ⟨fun x => (derivAvg b hb j x).differentiableAt, by simp, ih (hd' hb) _⟩

private def ft (b : ℝ → ℝ) (y : ℝ) : ℂ := laplace (fun x ↦ b x) (Complex.I*y)

private lemma ft_avg {b : ℝ → ℝ} (hb : Continuous b) {I : Set ℝ} (hI : IsCompact I)
    (h : ∀ x, x ∉ I → ∀ s ∈ S, F b 1 x s = 0) (y : ℝ) :
    ft (avg b 1) y = ∫ s in S, ft b (y*s) := by
  let z := Complex.I*y
  let w (x s : ℝ) := Complex.exp (z*x) * F b 1 x s
  have hw : IntegrableOn (Function.uncurry w) (I ×ˢ S) (volume.prod volume) :=
    ContinuousOn.integrableOn_compact (hI.prod isCompact_Icc)
      ((show Continuous (fun x : ℝ × ℝ ↦ Complex.exp (z*x.1)) by fun_prop).continuousOn.mul
        (Complex.continuous_ofReal.comp_continuousOn (cont hb 1)))
  rw [IntegrableOn, ← Measure.prod_restrict] at hw
  unfold ft laplace avg
  simp_rw [← integral_complex_ofReal, ← integral_const_mul]
  change (∫ x, ∫ s in S, w x s) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := I), integral_integral_swap hw]
  · refine setIntegral_congr_fun measurableSet_Icc (fun s hs => ?_)
    have hn := posS hs
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [w, h x hx s hs])]
    have hn' : (s : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    apply mul_left_cancel₀ hn'
    rw [← integral_const_mul, ← Complex.real_smul, ← abs_of_pos hn, ← Measure.integral_comp_div]
    rw [abs_of_pos hn]
    congr 1
    ext1 x
    simp only [w, F, z, pow_one]
    push_cast
    rw [show Complex.I * (y*s) * (x/s) = Complex.I * y * x by field_simp]
    field_simp
  · intro x hx
    refine (setIntegral_congr_fun measurableSet_Icc (g := fun _ => 0) (fun s hs => ?_)).trans (integral_zero ..)
    simp [w, h x hx s hs]

private def corr (b : ℝ → ℝ) :=
  convolution b (fun x => b (-x)) (ContinuousLinearMap.mul ℝ ℝ) volume

private lemma ft_conv (f : ℝ → ℝ) (h : Continuous f) (hc : HasCompactSupport f)
    (v : ℝ) :
    ft (corr f) v =
      ft f v * conj (ft f v) := by
  let z := Complex.I * v
  let g (x : ℝ) := Complex.exp (z * x) * f x
  have hi : Integrable g :=
    Continuous.integrable_of_hasCompactSupport (by unfold g; fun_prop)
      ((hc.comp_left Complex.ofReal_zero).mul_left)
  have hr (x : ℝ) : conj (Complex.exp (z * ↑(-x))) = Complex.exp (z * x) := by
    simp [← Complex.exp_conj,z]
  trans ∫ y, convolution g (fun x => conj (g (-x))) (ContinuousLinearMap.mul ℝ ℂ) volume y
  · apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    simp only [corr,convolution]
    rw [← integral_complex_ofReal,← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change Complex.exp (z * y) * (f x * f (-(y - x)) : ℝ) = g x * conj (g (-(y - x)))
    rw [show z * y = z * x + z * ↑(y - x) by push_cast; ring,
      Complex.exp_add, Complex.ofReal_mul]
    simp only [g,map_mul,Complex.conj_ofReal,hr]
    ring
  · have hi' : Integrable (fun x => conj (g (-x))) :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hi.comp_neg
    rw [integral_convolution (ContinuousLinearMap.mul ℝ ℂ) hi hi', integral_conj,
      integral_neg_eq_self]
    rfl

private def scale (b : ℝ → ℝ) (s x : ℝ) := b (x/s) / s

private lemma scale_comm (b : ℝ → ℝ) (x s : ℝ) (hs : s ∈ S) :
    corr (scale b s) x = F (corr b) 1 x s := by
  let g (t : ℝ) := b t * b (-(x/s-t))
  trans ∫ t, g (t/s) / s^2
  · refine integral_congr_ae (.of_forall fun t ↦ ?_)
    change b _ / s * (b _ / s) = b _ * b _ / s^2
    rw [neg_div, sub_div]
    ring
  · have hn := posS hs
    rw [integral_div, Measure.integral_comp_div, abs_of_pos hn, smul_eq_mul, F, pow_one]
    change _ = (∫ t, g t) / s
    field_simp

private lemma ft_pos {b : ℝ → ℝ} (hb : Continuous b) (hc : HasCompactSupport b)
    (h0 : ft b 0 ≠ 0) (y : ℝ) : 0 < ∫ s in S, ‖ft b (y*s)‖^2 := by
  have ha : AnalyticOnNhd ℝ (fun s ↦ ft b (y*s)) Set.univ := by
    intro s _
    have hy : AnalyticAt ℝ (fun t : ℝ ↦ Complex.I * (↑(y*t) : ℂ)) s := by
      push_cast
      exact analyticAt_const.mul (analyticAt_const.mul (Complex.ofRealCLM.analyticAt _))
    refine (analyticAt_laplace (f := fun x ↦ ↑(b x)) (Eventually.of_forall fun w ↦ ?_) |>.restrictScalars).comp hy
    exact Continuous.integrable_of_hasCompactSupport
      ((by fun_prop : Continuous (fun x : ℝ ↦ Complex.exp (w*x))).mul
        (Complex.continuous_ofReal.comp hb))
      (hc.comp_left Complex.ofReal_zero).mul_left
  have hm := ha.continuousOn.norm.pow 2
  have ht : ∃ s ∈ Set.Ioo (1:ℝ) 2, ft b (y*s) ≠ 0 := by
    by_contra! hz
    have he := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ (3/2)) (eventually_mem_set.mpr (Ioo_mem_nhds (by norm_num) (by norm_num)) |>.mono hz)
    exact h0 (by simpa using he (Set.mem_univ 0))
  rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun s ↦ sq_nonneg _)
      ((hm.mono (Set.subset_univ S)).integrableOn_compact isCompact_Icc)]
  obtain ⟨s,hs,hne⟩ := ht
  exact Measure.measure_pos_of_mem_nhds _ (inter_mem
    ((hm.continuousAt univ_mem).eventually_ne (by simpa using hne)) (Icc_mem_nhds hs.1 hs.2))

/-- Kernel of arbitrarily small radius. -/
theorem exists_radius {r : ℝ} (hr : 0 < r) : ∃ k : Kernel, k.radius = r := by
  let b : ContDiffBump (0 : ℝ) := ⟨r/8,r/4,by positivity,by linarith⟩
  let f x := ∫ s in S, corr (scale b s) x
  have he : f = avg (corr b) 1 := funext fun x =>
    setIntegral_congr_fun measurableSet_Icc (scale_comm _ x)
  have hd : ContDiff ℝ ∞ (corr b) :=
    b.hasCompactSupport.contDiff_convolution_left _ b.contDiff (b.continuous.comp continuous_neg).locallyIntegrable
  have small (x : ℝ) (hx : b x ≠ 0) : |x| < r/4 := by
    change x ∈ Function.support b at hx
    rwa [b.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  have hs (x : ℝ) (hx : x ∉ Set.Icc (-r) r) (s : ℝ) (hs : s ∈ S) :
      F (corr b) 1 x s = 0 := by
    suffices corr b (x/s) = 0 by simp [F,this]
    refine (integral_congr_ae (.of_forall fun t ↦ ?_)).trans (integral_zero ..)
    change b t * b (-(x/s - t)) = 0
    by_contra h
    have h₁ := abs_lt.mp (small _ (left_ne_zero_of_mul h))
    have h₂ := abs_lt.mp (small _ (right_ne_zero_of_mul h))
    have hl := (lt_div_iff₀ (posS hs)).mp (show -(r/2) < x/s by linarith)
    have hu := (div_lt_iff₀ (posS hs)).mp (show x/s < r/2 by linarith)
    apply hx
    constructor <;> nlinarith [hs.2]
  refine ⟨⟨f, ?_, he.symm ▸ smooth_avg hd 1, r, ?_, ?_⟩, rfl⟩
  · rw [he]
    intro x
    apply setIntegral_nonneg measurableSet_Icc
    exact fun s hs ↦ div_nonneg
      (integral_nonneg (fun _ ↦ mul_nonneg b.nonneg b.nonneg))
      (pow_nonneg (posS hs).le _)
  · intro x hn
    apply abs_le.mpr
    by_contra h
    rw [he] at hn
    exact hn ((setIntegral_congr_fun measurableSet_Icc (hs _ h)).trans (integral_zero ..))
  · have h0 : ft b 0 ≠ 0 := by
      have hp : 0 < ∫ t, b t :=
        b.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero b.hasCompactSupport
          (fun _ ↦ b.nonneg) (x := 0) (by
            rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
            norm_num)
      simpa [ft,laplace,integral_complex_ofReal] using hp.ne'
    intro y
    rw [he]
    refine ⟨_,ft_pos b.continuous b.hasCompactSupport h0 y,?_⟩
    change ft _ _ = _
    rw [ft_avg hd.continuous isCompact_Icc hs, ← integral_complex_ofReal]
    exact integral_congr_ae (.of_forall fun s ↦ by
      dsimp only
      rw [ft_conv _ b.continuous b.hasCompactSupport, Complex.mul_conj', Complex.ofReal_pow])

end Kernel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery
