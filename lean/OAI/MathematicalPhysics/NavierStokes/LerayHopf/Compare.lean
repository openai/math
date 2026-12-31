module

public import OAI.MathematicalPhysics.NavierStokes.LerayHopf.Common
public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Equation
import OAI.MathematicalPhysics.NavierStokes.LerayHopf.Forms
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.SobolevComparison
import OAI.Analysis.ODE.CompleteFlow.Basic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic


open OAI.Analysis OAI.Analysis.Fourier.WeightedSobolev HeatKernel
open OAI.Analysis.ODE.CompleteFlow VectorCalculus
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
open Set _root_.MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace LerayHopf
open scoped FastVector FastLp FastSob

variable {ν T : ℝ} {u : ℝ → H0} {f : H0} {v : ℝ → H3}

namespace EnergySolution

/-! ## Testing with moving tests -/

private lemma lip (hu : EnergySolution ν f u) : ∃ K > 0, ∀ t, 0 ≤ t → ∀ φ ψ,
    ‖weakRhs ν 1 (u t) φ - weakRhs ν 1 (u t) ψ‖ ≤ K * dist φ ψ := by
  obtain ⟨K, p, h⟩ := weak_bound ν 1 ‖f‖
  refine ⟨K, p, fun t ht φ ψ => ?_⟩
  rw [← weak_sub, dist_eq_norm]
  exact h _ (hu.bound t ht) _

/-- The defining test identity extends to solenoidal H³ tests by density. -/
private lemma fixed (hu : EnergySolution ν f u) {φ : H3} (hφ : Solenoidal φ)
    {t} (ht : 0 ≤ t) :
    ⟪u t, toH0 φ⟫ - ⟪f, toH0 φ⟫ = ∫ s in 0..t, weakRhs ν 1 (u s) φ := by
  have cont : Continuous (fun φ => ∫ s in 0..t, weakRhs ν 1 (u s) φ) := by
    obtain ⟨K, p, h⟩ := hu.lip
    refine (LipschitzWith.of_dist_le_mul
      (K := ⟨K * |t - 0|, mul_nonneg p.le (abs_nonneg _)⟩) ?_).continuous
    intro ψ χ
    rw [dist_eq_norm, ← intervalIntegral.integral_sub (hu.int_weak ht ψ) (hu.int_weak ht χ)]
    change _ ≤ K * |t - 0| * dist ψ χ
    rw [mul_right_comm]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le ht]
    exact fun s hs => h _ hs.1.le ψ χ
  obtain ⟨ψ, sol, sm, cp, tend⟩ := approx_compact hφ
  have h : Tendsto (fun n => toH0 (ψ n)) atTop (𝓝 (toH0 φ)) :=
    (toH0.continuous.tendsto φ).comp tend
  exact tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_const_nhds.inner h).sub (tendsto_const_nhds.inner h))
    ((cont.tendsto φ).comp tend)
    (.of_forall fun n => hu.pde _ (sm n) (cp n) (sol n) t ht)

private lemma error_deriv (hu : EnergySolution ν f u) (hv : ContinuousOn v (Icc 0 T))
    {x} (hx : x ∈ Icc 0 T) :
    HasDerivWithinAt (fun y => ∫ r in x..y, weakRhs ν 1 (u r) (v y) - weakRhs ν 1 (u r) (v r))
      0 (Icc 0 T) x := by
  obtain ⟨K, p, h⟩ := hu.lip
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨δ, d, hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hv) (ε / K) (div_pos he p)
  filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x d)] with y hy (hxy : dist y x < δ)
  rw [smul_zero, intervalIntegral.integral_same, sub_zero, sub_zero]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r hr
  have hm := ordConnected_Icc.uIcc_subset hx hy (Ioc_subset_Icc_self hr)
  rw [dist_comm] at hxy
  have near := (Real.dist_le_of_mem_uIcc right_mem_uIcc (Ioc_subset_Icc_self hr)).trans_lt hxy
  exact (h r hm.1 _ _).trans ((lt_div_iff₀' p).mp (hd y hy r hm near)).le

/-- The pairing with v, minus the integral testing against v, has the expected
derivative. For y varying near x, use the weak equation with test v(y) between
x and y. Replacing that test under the integral by v(r) costs o(y−x), so the
pairing only contributes ⟪u(x),v(y)⟫ for purposes of differentiation. -/
private lemma moving (hu : EnergySolution ν f u) (hv : ContinuousOn v (Icc 0 T))
    (sol : ∀ t ∈ Icc 0 T, Solenoidal (v t)) {x} (hx : x ∈ Icc 0 T) {d : H0}
    (hd : HasDerivWithinAt (fun t => toH0 (v t)) d (Icc 0 T) x) :
    HasDerivWithinAt (fun t => ⟪u t, toH0 (v t)⟫ - ∫ r in 0..t, weakRhs ν 1 (u r) (v r))
      ⟪u x, d⟫ (Icc 0 T) x := by
  have pair : HasDerivWithinAt (fun t => ⟪u x, toH0 (v t)⟫) ⟪u x, d⟫ (Icc 0 T) x :=
    (innerSL ℝ (u x)).hasFDerivAt.comp_hasDerivWithinAt x hd
  have h := (pair.fun_add (hu.error_deriv hv hx)).sub_const
    (∫ r in 0..x, weakRhs ν 1 (u r) (v r))
  rw [add_zero] at h
  refine h.congr_of_mem (fun y hy => ?_) hx
  have fx := hu.int_weak hx.1 (v y)
  have fy := hu.int_weak hy.1 (v y)
  have mx := hu.int_wave hx.1 (hv.mono (Icc_subset_Icc_right hx.2))
  have my := hu.int_wave hy.1 (hv.mono (Icc_subset_Icc_right hy.2))
  rw [intervalIntegral.integral_sub (fx.symm.trans fy) (mx.symm.trans my),
    ← intervalIntegral.integral_interval_sub_left fy fx,
    ← intervalIntegral.integral_interval_sub_left my mx,
    ← hu.fixed (sol y hy) hy.1, ← hu.fixed (sol y hy) hx.1]
  abel

end EnergySolution

/-! ## Relative energy -/

private def rate (ν : ℝ) (u : H0) (v : H3) :=
  2 * ⟪toH0 v - u, rhs ν 1 v⟫ - 2 * weakRhs ν 1 u v - 2 * ν * diss u

private def budget (A : ℝ) (G : ℝ → ℝ) (t : ℝ) : ℝ := A + ∫ r in uIoc 0 t, G r

private lemma EnergySolution.int_pair (hu : EnergySolution ν f u) (hT : 0 ≤ T) {a b : ℝ → H0}
    (ha : ContinuousOn a (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T)) :
    IntervalIntegrable (fun t => ⟪a t - u t, b t⟫) volume 0 T := by
  have c := (ha.norm.add (continuousOn_const (c := ‖f‖))).mul hb.norm
  refine (c.intervalIntegrable_of_Icc hT).mono_fun' ?_ ?_ <;> rw [uIoc_of_le hT]
  · exact ((ha.aestronglyMeasurable measurableSet_Icc).sub
      (hu.meas.mono_set (fun _ ht => ht.1))).inner
      (hb.aestronglyMeasurable measurableSet_Icc) |>.mono_set Ioc_subset_Icc_self
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right
        ((norm_sub_le ..).trans (add_le_add le_rfl (hu.bound t ht.1.le))) (norm_nonneg _))

/-- Add the correction ‖v‖² − 2⟨u,v⟩ to the basic energy inequality. -/
private lemma EnergySolution.relative
    (hu : EnergySolution ν f u) (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T))
    (sol : ∀ t ∈ Icc 0 T, Solenoidal (v t))
    (der : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => toH0 (v s)) (rhs ν 1 (v t)) (Icc 0 T) t) :
    IntervalIntegrable (fun t => rate ν (u t) (v t)) volume 0 T ∧
    ∀ t ∈ Icc 0 T, ‖u t - toH0 (v t)‖ ^ 2 ≤
      budget (‖f - toH0 (v 0)‖ ^ 2) (fun s => rate ν (u s) (v s)) t := by
  have correction (t) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun s => ‖toH0 (v s)‖ ^ 2 -
        2 * (⟪u s, toH0 (v s)⟫ - ∫ r in 0..s, weakRhs ν 1 (u r) (v r)))
        (2 * ⟪toH0 (v t) - u t, rhs ν 1 (v t)⟫) (Icc 0 T) t := by
    rw [inner_sub_left, mul_sub]
    exact (der t ht).norm_sq.sub ((hu.moving hv sol ht (der t ht)).const_mul 2)
  have ip := (hu.int_pair hT (toH0.continuous.comp_continuousOn hv)
    ((continuous_rhs ν 1).comp_continuousOn hv)).const_mul 2
  simp only [Function.comp_apply] at ip
  have iw := (hu.int_wave hT hv).const_mul 2
  have ie := (hu.int_diss T hT).const_mul (2 * ν)
  refine ⟨(ip.sub iw).sub ie, fun t ht => ?_⟩
  have sub := uIcc_subset_uIcc_left (Icc_subset_uIcc ht)
  replace ip := ip.mono_set sub
  replace iw := iw.mono_set sub
  replace ie := ie.mono_set sub
  unfold rate budget
  rw [uIoc_of_le ht.1, ← intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_sub (ip.sub iw) ie, intervalIntegral.integral_sub ip iw,
    integral_deriv_uIcc correction ip ((uIcc_of_le hT) ▸ sub),
    intervalIntegral.integral_same, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, norm_sub_sq_real, norm_sub_sq_real, ← hu.init]
  linear_combination hu.energy.2 t ht.1

/-! ## Grönwall with nonnegative slack -/

private lemma pick_last_half (hT : 0 < T) {p : ℝ → ℝ} {X : ℝ}
    (hi : IntegrableOn p (uIoc 0 T))
    (hp : ∀ᵐ t ∂(volume.restrict (uIoc 0 T)), 0 ≤ p t)
    (hb : (∫ t in uIoc 0 T, p t) ≤ X) :
    ∃ᵐ t ∂(volume.restrict (uIoc 0 T)), t ∈ Icc (T / 2) T ∧ p t ≤ (T / 2)⁻¹ * X := by
  have sub : Ioc (T / 2) T ⊆ uIoc 0 T := by
    rw [uIoc_of_le hT.le]
    exact Ioc_subset_Ioc_left (half_pos hT).le
  have ne : volume.restrict (Ioc (T / 2) T) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioc, sub_half]
    exact (ENNReal.ofReal_pos.mpr (half_pos hT)).ne'
  have often : ∃ᵐ t ∂(volume.restrict (Ioc (T / 2) T)), p t ≤ ⨍ r in Ioc (T / 2) T, p r :=
    frequently_ae_iff.mpr (measure_le_average_pos ne (hi.mono_set sub)).ne'
  refine Frequently.filter_mono ?_ (ae_mono (Measure.restrict_mono sub le_rfl))
  refine (often.and_eventually (ae_restrict_mem measurableSet_Ioc)).mono
    fun t ⟨ht, hm⟩ => ⟨Ioc_subset_Icc_self hm, ht.trans ?_⟩
  rw [setAverage_eq, Real.volume_real_Ioc_of_le (half_lt_self hT).le, sub_half]
  exact mul_le_mul_of_nonneg_left
    ((setIntegral_mono_set hi hp (.of_forall sub)).trans hb) (by positivity)

/-- If Y = A + ∫G is nonnegative and G ≤ cY a.e., Grönwall bounds not
just Y but also the integrated slack ∫(cY−G); pick a time by averaging. -/
private lemma gronwall_slack (hT : 0 < T) {A : ℝ} (hA : 0 ≤ A) {G c : ℝ → ℝ}
    (iG : IntervalIntegrable G volume 0 T) (ic : IntervalIntegrable c volume 0 T)
    (hc : ∀ t ∈ Icc 0 T, 0 ≤ c t)
    (hn : ∀ t ∈ Icc 0 T, 0 ≤ budget A G t)
    (hle : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), G t ≤ c t * budget A G t) :
    let X := A * Real.exp (∫ r in uIoc 0 T, c r)
    (∀ t ∈ Icc 0 T, budget A G t ≤ X) ∧
      ∃ᵐ t ∂(volume.restrict (Ioc 0 T)),
        t ∈ Icc (T / 2) T ∧ c t * budget A G t - G t ≤ (T / 2)⁻¹ * X := by
  intro X
  rw [← uIcc_of_le hT.le] at hc hn ⊢
  rw [← uIoc_of_le hT.le] at hle ⊢
  let H t := c t * budget A G t
  have iH : IntervalIntegrable H volume 0 T :=
    ic.mul_continuousOn (continuousOn_const.add (continuousOn_integral_uIoc iG))
  have jG := intervalIntegrable_iff.mp iG
  have jH := intervalIntegrable_iff.mp iH
  have dom (t) (ht : t ∈ uIcc 0 T) : budget A G t ≤ budget A H t := by
    rw [uIcc_of_le hT.le] at ht
    have sub : uIoc 0 t ⊆ uIoc 0 T := by
      rw [uIoc_of_le ht.1, uIoc_of_le hT.le]; exact Ioc_subset_Ioc_right ht.2
    exact add_le_add le_rfl (integral_mono_ae (jG.mono_set sub) (jH.mono_set sub)
      (ae_restrict_of_ae_restrict_of_subset sub hle))
  have bound : budget A H T ≤ X :=
    gronwall_of_integral ic iH hc hA
      (fun t ht => mul_le_mul_of_nonneg_left (dom t ht) (hc t ht)) (fun _ _ => le_rfl)
  constructor
  · intro t ht
    exact (dom t ht).trans ((add_le_add le_rfl (integral_uIoc_mono_right iH
      (fun s hs => mul_nonneg (hc s hs) (hn s hs)) ht)).trans bound)
  · refine pick_last_half (p := fun t => H t - G t) hT (jH.sub jG)
      (hle.mono (fun _ h => sub_nonneg.mpr h)) ?_
    rw [integral_sub jH jG]
    rw [sub_eq_add_neg, add_comm]
    exact (add_le_add (neg_le_iff_add_nonneg.mpr (hn T right_mem_uIcc)) le_rfl).trans bound

/-! ## Putting it together -/

private lemma discount_sq {t x M : ℝ} (ht : 0 < t) (hx : 0 ≤ x)
    (h : t ^ (1 / 4 : ℝ) * x ≤ M) :
    x ^ 2 ≤ M ^ 2 * t ^ (-(1 / 2) : ℝ) := by
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀' (by positivity),
    show (1 / 2 : ℝ) = 1 / 4 * (2 : ℕ) by norm_num, Real.rpow_mul_natCast ht.le, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h _

/-- The cross inequality, with a uniform integrable coefficient; pay for
the whole H¹ norm from the slack by adding ν to the coefficient. -/
private lemma coefficient (hν : 0 < ν) (T M : ℝ) :
    ∃ c, IntervalIntegrable c volume 0 T ∧ (∀ t ∈ Icc 0 T, 0 ≤ c t) ∧
      ∀ {u : H1} {v : H3}, Solenoidal u → Solenoidal v → ∀ t : ℝ,
        0 < t → t ^ (1 / 4 : ℝ) * ‖toSup v‖ ≤ M →
        rate ν (toH0 u) v + ν * ‖u - toH1 v‖ ^ 2 ≤ c t * ‖toH0 u - toH0 v‖ ^ 2 := by
  obtain ⟨K, hK, cross⟩ := rhs_cross hν
  refine ⟨fun t => K * (M ^ 2 * t ^ (-(1 / 2) : ℝ)) + ν, ?_, ?_, ?_⟩
  · refine IntervalIntegrable.add ?_ intervalIntegrable_const
    exact ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _).const_mul _
  · rintro t ⟨ht, -⟩
    positivity
  · intro u v hu hv t ht hd
    apply le_trans (b := (K * ‖toSup v‖ ^ 2 + ν) * ‖toH0 u - toH0 v‖ ^ 2)
    · rw [rate, diss_toH0, norm_H1_sq, map_sub, toH0_toH1]
      linear_combination cross hu hv
    · exact mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left (discount_sq ht (norm_nonneg _) hd) hK.le) le_rfl)
        (sq_nonneg _)

private lemma factor (hν : 0 < ν) {E : ℝ} (hE : 0 < E) (k : ℝ) :
    ∃ C > 0, ∀ {a b : ℝ}, 0 ≤ a →
      (b ^ 2 ≤ a ^ 2 * E ∨ ν * b ^ 2 ≤ k * (a ^ 2 * E)) → b ≤ C * a := by
  have pos := hE.trans_le (le_max_left E (ν⁻¹ * (k * E)))
  refine ⟨_, Real.sqrt_pos_of_pos pos, fun {a b} ha h => le_of_sq_le_sq ?_
    (mul_nonneg (Real.sqrt_nonneg _) ha)⟩
  rw [mul_comm _ a, mul_pow, Real.sq_sqrt pos.le]
  rcases h with h | h
  · exact h.trans (mul_le_mul_of_nonneg_left (le_max_left ..) (sq_nonneg _))
  · rw [← le_inv_mul_iff₀ hν, mul_left_comm k, mul_left_comm ν⁻¹] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (sq_nonneg _))

public theorem comparison {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) (M : ℝ) :
    ∃ C > 0, ∀ {f u} (_ : EnergySolution ν f u) {g : H3}, Solenoidal g →
      T < SobolevSolution.lifespan ν 1 g → Discounted (SobolevSolution.solution ν 1 g) T M →
        (∀ t ∈ Icc 0 T, ‖u t - toH0 (SobolevSolution.solution ν 1 g t)‖ ≤ C * ‖f - toH0 g‖) ∧
        ∃ᵐ t ∂(volume.restrict (Ioi 0)), t ∈ Icc (T / 2) T ∧
          ∃ d : H1, u t - toH0 (SobolevSolution.solution ν 1 g t) =
            toH0 d ∧ ‖d‖ ≤ C * ‖f - toH0 g‖ := by
  obtain ⟨c, ic, hc, cross⟩ := coefficient hν T M
  obtain ⟨C, pos, scale⟩ :=
    factor hν (Real.exp_pos (∫ t in uIoc 0 T, c t)) (T / 2)⁻¹
  refine ⟨C, pos, ?_⟩
  intro f u hu g hg life discount
  let v := SobolevSolution.solution ν 1 g
  have l := lwp hν 1
  have sol (t) (ht : t ∈ Icc 0 T) : Solenoidal (v t) :=
    l.solenoidal hg ht.1 (lt_of_le_of_lt (EReal.coe_le_coe ht.2) life)
  obtain ⟨iG, energy⟩ := hu.relative (v := v) hT.le (l.continuous life)
    sol (fun _ ht => sol_deriv hν life ht)
  rw [show v 0 = g from l.solution_zero g] at energy
  let G t := rate ν (u t) (v t)
  let Y := budget (‖f - toH0 g‖ ^ 2) G
  have hn (t) (ht : t ∈ Icc 0 T) : 0 ≤ Y t := (sq_nonneg _).trans (energy t ht)
  have slack : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      ∃ d : H1, u t - toH0 (v t) = toH0 d ∧ G t + ν * ‖d‖ ^ 2 ≤ c t * Y t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae_restrict_of_subset
      Ioc_subset_Ioi_self hu.lifted] with t ht lifted
    have hm := Ioc_subset_Icc_self ht
    refine ⟨liftH1 (u t) - toH1 (v t), by rw [map_sub, lifted, toH0_toH1], ?_⟩
    have hs : Solenoidal (liftH1 (u t)) := by
      rw [← toH0_coe, lifted]
      exact hu.sol t hm.1
    have h := cross hs (sol t hm) t ht.1 (discount t ht)
    rw [lifted] at h
    exact h.trans (mul_le_mul_of_nonneg_left (energy t hm) (hc t hm))
  have hle : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), G t ≤ c t * Y t :=
    slack.mono fun _ ⟨_, _, h⟩ =>
      (le_add_of_nonneg_right (mul_nonneg hν.le (sq_nonneg _))).trans h
  obtain ⟨bound, often⟩ := gronwall_slack hT (sq_nonneg _) iG ic hc hn hle
  constructor
  · exact fun t ht => scale (norm_nonneg _) (.inl ((energy t ht).trans (bound t ht)))
  · refine Frequently.filter_mono ?_ (ae_mono (Measure.restrict_mono
      (show Ioc 0 T ⊆ Ioi 0 from Ioc_subset_Ioi_self) le_rfl))
    refine (often.and_eventually slack).mono fun t ⟨⟨ht, small⟩, d, eq, h⟩ => ?_
    exact ⟨ht, d, eq, scale (norm_nonneg _) (.inr ((le_sub_iff_add_le'.mpr h).trans small))⟩

public lemma EnergySolution.tendsto_strong (hu : EnergySolution ν f u) {T : ℝ}
    (hT : 0 < T) (M : ℝ) {ι : Type*} {g : ι → H3} {l : Filter ι}
    (cv : Tendsto (fun n => toH0 (g n)) l (𝓝 f))
    (h : ∀ᶠ n in l, Solenoidal (g n) ∧ T < SobolevSolution.lifespan ν 1 (g n) ∧
      Discounted (SobolevSolution.solution ν 1 (g n)) T M)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => toH0 (SobolevSolution.solution ν 1 (g n) t)) l (𝓝 (u t)) := by
  obtain ⟨C, -, comp⟩ := comparison hu.pos hT M
  have lim := (tendsto_iff_norm_sub_tendsto_zero.mp cv).const_mul C
  rw [mul_zero] at lim
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ lim)
  filter_upwards [h] with n hn
  rw [norm_sub_rev, norm_sub_rev (toH0 (g n))]
  exact (comp hu hn.1 hn.2.1 hn.2.2).1 t ht

/-- Weak–strong uniqueness from H³ data. -/
public theorem agree_strong {ν : ℝ} {g : H3} {u}
    (hu : EnergySolution ν (toH0 g) u) {T : ℝ} (hT : 0 ≤ T)
      (life : T < SobolevSolution.lifespan ν 1 g) :
    u T = toH0 (SobolevSolution.solution ν 1 g T) := by
  have l := lwp hu.pos 1
  rcases hT.eq_or_lt with rfl | pos
  · exact hu.init.trans (congrArg toH0 (l.solution_zero g).symm)
  have sol : Solenoidal g := by
    rw [← toH0_coe]
    exact hu.sol_init
  have c : ContinuousOn (fun t => t ^ (1 / 4 : ℝ) * ‖toSup (SobolevSolution.solution ν 1 g t)‖)
      (Icc 0 T) :=
    (continuousOn_id.rpow_const (fun _ _ => .inr (by norm_num))).mul
      (toSup.continuous.comp_continuousOn (l.continuous life)).norm
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn c).bddAbove
  have discount : Discounted (SobolevSolution.solution ν 1 g) T M := fun t ht =>
    hM ⟨t, Ioc_subset_Icc_self ht, rfl⟩
  obtain ⟨_, _, est⟩ := comparison hu.pos pos M
  have h := (est hu sol life discount).1 T ⟨hT, le_rfl⟩
  rwa [sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h

local notation "p" => (1 / 4 : ℝ)

/-! ## Weak–mild uniqueness -/

/-- Compare strong solutions from a family of data close, in sup norm, to a small
forward shift along the mild solution. -/
lemma shifted {f : Leb ⊤ R3} (hν : 0 < ν) (hT : 0 < T)
    (hl : T < BoundedMild.lifespan ν f) {g : ℝ → H3}
    (h : Tendsto (fun s => BoundedMild.solution ν f s - toSup (g s)) (𝓝[>] 0) (𝓝 0)) :
    (∃ B, ∀ᶠ s in 𝓝[>] (0 : ℝ), T < SobolevSolution.lifespan ν 1 (g s) ∧
      Discounted (SobolevSolution.solution ν 1 (g s)) T B) ∧
    Tendsto (fun s => toSup (SobolevSolution.solution ν 1 (g s) T))
      (𝓝[>] 0) (𝓝 (BoundedMild.solution ν f T)) := by
  let v := BoundedMild.solution ν f
  obtain ⟨T', gt, l⟩ := EReal.exists_between_coe_real hl
  replace gt := EReal.coe_lt_coe_iff.mp gt
  obtain ⟨M, hn, bound⟩ := (BoundedMild.solves hν l).toTraj.bdd_nonneg
  obtain ⟨C, -, δ, hδ, est⟩ := BoundedMild.stable hν T M
  have err : Tendsto (fun s => C * ‖v s - toSup (g s)‖) (𝓝[>] 0) (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using h.norm.const_mul C
  have ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T,
      t < SobolevSolution.lifespan ν 1 (g s) ∧ ‖v (s + t)‖ ≤ M ∧
      dist (toSup (SobolevSolution.solution ν 1 (g s) t)) (v (s + t)) ≤ C * ‖v s - toSup (g s)‖ := by
    filter_upwards [Icc_mem_nhdsGT (sub_pos.mpr gt),
      h.eventually (Metric.closedBall_mem_nhds _ hδ)] with s hs near t ht
    have mem {r} (hr : r ∈ Icc 0 T) : s + r ∈ Icc 0 T' :=
      ⟨add_nonneg hs.1 hr.1, (add_le_add hs.2 hr.2).trans_eq (sub_add_cancel ..)⟩
    have life {r} (hr : r ∈ Icc 0 T) := (EReal.coe_le_coe (mem hr).2).trans_lt l
    have sl : s < BoundedMild.lifespan ν f := by simpa using life (left_mem_Icc.mpr hT.le)
    have b : Volterra.Bound 0 t M (BoundedMild.solution ν (v s)) := by
      intro r hr
      replace hr := Icc_subset_Icc_right ht.2 hr
      rw [← BoundedMild.restart hν hs.1 hr.1 (life hr)]
      exact bound (mem hr)
    obtain ⟨lt, e⟩ := est t ht (v s) (toSup (g s))
      ((BoundedMild.restart_lifespan hν hs.1 sl).mp (life ht)) b (by simpa using near)
    have hw : SobolevSolution.Good (.polynomial 3) := SobolevSolution.good_polynomial (by decide)
    replace lt := lt.trans_eq (BoundedMild.lifespan_toLp hw hν _)
    refine ⟨lt, bound (mem ht), ?_⟩
    dsimp only [v]
    rw [← BoundedMild.solution_toLp hw hν ht.1 lt, dist_comm, dist_eq_norm,
      BoundedMild.restart hν hs.1 ht.1 (life ht)]
    exact e
  constructor
  · refine ⟨T ^ p * (1 + M), ?_⟩
    filter_upwards [ev, err.eventually (ge_mem_nhds zero_lt_one)] with s hs small
    refine ⟨(hs T (right_mem_Icc.mpr hT.le)).1, fun t ht => ?_⟩
    obtain ⟨-, b, e⟩ := hs t (Ioc_subset_Icc_self ht)
    rw [dist_eq_norm] at e
    exact mul_le_mul (Real.rpow_le_rpow ht.1.le ht.2 (by norm_num : 0 ≤ p))
      ((norm_le_norm_sub_add ..).trans (add_le_add (e.trans small) b)) (norm_nonneg _) (by positivity)
  · have c : ContinuousAt v T :=
      ((BoundedMild.solves hν l).cont T ⟨hT, gt.le⟩).continuousAt (Ioc_mem_nhds hT gt)
    have add : Tendsto (fun s => s + T) (𝓝[>] 0) (𝓝 T) := by
      nth_rw 2 [← zero_add T]
      exact (tendsto_id.mono_left nhdsWithin_le_nhds).add_const T
    apply (c.tendsto.comp add).congr_dist
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (ev.mono fun s hs => ?_) err
    exact (dist_comm ..).trans_le (hs T (right_mem_Icc.mpr hT.le)).2.2

/-- Weak–strong uniqueness against the bounded mild solution. -/
public theorem agree_mild {ν : ℝ} {w : H0} {u}
    (hu : EnergySolution ν w u) {f : Leb ⊤ R3} (e : f =ᵐ[volume] w)
    {T : ℝ} (hT : 0 ≤ T) (hl : T < BoundedMild.lifespan ν f) :
    BoundedMild.solution ν f T =ᵐ[volume] (u T) := by
  have hν := hu.pos
  rcases hT.eq_or_lt with rfl | hT
  · rwa [hu.init, BoundedMild.solution_zero hν]
  -- Compare the heat approximation against a shifted mild solution.
  -- Independently it approximates the weak solution by relative energy.
  let g s := smoothTo (ν * s) w
  have near : Tendsto (fun s => BoundedMild.solution ν f s - toSup (g s)) (𝓝[>] 0) (𝓝 0) :=
    (BoundedMild.tendsto_solution_sub_free hν f).congr' (eventually_mem_nhdsWithin.mono fun _ hs =>
      congrArg _ (smoothTo_leb le_top (mul_pos hν hs) e).symm)
  obtain ⟨⟨B, ev⟩, c⟩ := shifted hν hT hl near
  have c₂ : Tendsto (fun s => toH0 (SobolevSolution.solution ν 1 (g s) T)) (𝓝[>] 0) (𝓝 (u T)) := by
    have scale : Tendsto (ν * ·) (𝓝[>] 0) (𝓝[>] 0) :=
      map_le_iff_le_comap.mpr (comap_mulLeft_nhdsGT_zero hν).ge
    refine hu.tendsto_strong hT B ((smoothTo_limit (by decide) w).comp scale)
      ?_ (right_mem_Icc.mpr hT.le)
    filter_upwards [eventually_mem_nhdsWithin, ev] with s hs b
    exact ⟨smoothTo_sol hu.sol_init (mul_pos hν hs), b⟩
  have c₂' := (HartleySpace.toL2.continuous.tendsto _).comp c₂
  refine EventuallyEq.trans ?_ (u T).toL2_ae
  apply lp_ae_closed.mem_of_tendsto (c.prodMk_nhds c₂')
  refine .of_forall fun s => ?_
  let v := SobolevSolution.solution ν 1 (g s) T
  change toSup v =ᵐ[volume] (toH0 v).toL2
  rw [toH0_toL2]
  exact (sup_rep v).trans v.toL2_ae.symm

end LerayHopf

end

end OAI.MathematicalPhysics.NavierStokes
