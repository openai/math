module

public import OAI.MathematicalPhysics.NavierStokes.ClassicalBreakdown.Local.Energy
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Statement
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Curl
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Unforced
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Breakdown via the stable singularity

We integrate the differential inequality, fill holes, and have uniqueness
on regular intervals. Applied with the strong solution at the ball center
from Paper IV, this excludes any candidate global solution.
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace ClassicalBreakdown
open _root_.MeasureTheory Set Function
open scoped ContDiff FastVector

namespace Local
open Metric Filter
variable {T ν R d : ℝ}

/-! ## Hole filling -/

namespace Localized

variable {b A C H : ℝ}

def weight (H t : ℝ) := Real.exp (-H * t)

lemma wcont : Continuous (weight H) := (continuous_const.mul continuous_id).rexp

open intervalIntegral in
/-- Integrate the inequality from 0 with exponential weight. The actual
derivative needn't be bounded at zero; the majorant suffices. -/
lemma integrate {y f g : ℝ → ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hy : ContinuousOn y (Icc 0 b)) (hz : y 0 = 0)
    (hf : ContinuousOn f (Icc 0 b)) (hg : ContinuousOn g (Icc 0 b))
    (h : ∀ t ∈ Ioo 0 b, ∃ y', HasDerivAt y y' t ∧
      y' - H * y t + f t ≤ C + g t / 2) :
    weight H b * y b + (∫ t in (0 : ℝ)..b, weight H t * f t) ≤
      b * C + (∫ t in (0 : ℝ)..b, weight H t * g t) / 2 := by
  let z t := weight H t * y t
  let rhs t := C + weight H t * g t / 2 - weight H t * f t
  have hd t (ht : t ∈ Ioo 0 b) :
      HasDerivAt z (deriv z t) t ∧ deriv z t ≤ rhs t := by
    obtain ⟨y', dy, hl⟩ := h t ht
    have dw : HasDerivAt (weight H) (weight H t * (-H * 1)) t :=
      ((hasDerivAt_id' t).const_mul _).exp
    have dz : HasDerivAt z _ t := dw.mul dy
    rw [dz.deriv]
    refine ⟨dz, ?_⟩
    have hp : 0 < weight H t := Real.exp_pos _
    have hw : weight H t ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hH) ht.1.le)
    unfold rhs
    linear_combination (weight H t) * hl + C * hw
  have fc := wcont (H := H) |>.continuousOn.fun_mul hf
  have gc := (wcont (H := H) |>.continuousOn.fun_mul hg).div_const 2
  have cr : ContinuousOn rhs (Icc 0 b) := (continuousOn_const.add gc).sub fc
  have cz : ContinuousOn z (Icc 0 b) := wcont.continuousOn.mul hy
  have e := sub_le_integral_of_hasDeriv_right_of_le hb cz
    (fun t ht => (hd t ht).1.hasDerivWithinAt) (cr.integrableOn_compact isCompact_Icc)
    (fun t ht => (hd t ht).2)
  unfold z rhs at e
  have gi := gc.intervalIntegrable_of_Icc (μ := volume) hb
  rw [hz, mul_zero, sub_zero,
    intervalIntegral.integral_sub (intervalIntegrable_const.add gi)
      (fc.intervalIntegrable_of_Icc hb),
    intervalIntegral.integral_add intervalIntegrable_const gi,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_div] at e
  exact (le_sub_iff_add_le).mp e

/-- If next demand comes with coefficient 1/2, absorb upon taking sup. -/
lemma fill {J : ℝ → ℝ} {d₀ : ℝ}
    (hb : BddAbove (J '' Ioc 0 d₀))
    (h : ∀ d ∈ Ioc 0 d₀, J d ≤ C + J (d / 2) / 2) (hd : d ∈ Ioc 0 d₀) :
    J d ≤ 2 * C := by
  let s := J '' Ioc 0 d₀
  have hm : J d ∈ s := mem_image_of_mem _ hd
  have hi : sSup s ≤ C + sSup s / 2 := by
    apply csSup_le ⟨_, hm⟩
    rintro _ ⟨x, hx, rfl⟩
    have hp : x / 2 ∈ Ioc 0 d₀ := ⟨half_pos hx.1, (half_le_self hx.1.le).trans hx.2⟩
    exact (h x hx).trans (by gcongr; exact le_csSup hb (mem_image_of_mem _ hp))
  exact (le_csSup hb hm).trans (by change sSup s ≤ _; linarith)

variable {w : ℝ → Field} (h : Localized T A C H w) (hb : b ∈ Ioo 0 T)

include h hb

lemma cont_seg : ContinuousOn (uncurry w) (Icc 0 b ×ˢ univ) :=
  h.cont.mono fun _ ht =>
    ⟨ht.1.1.eq_or_lt.imp Eq.symm (fun hp => ⟨hp, ht.1.2.trans_lt hb.2⟩), trivial⟩

lemma slice {t} (ht : t ∈ Icc 0 b) : Continuous (w t) :=
  (h.cont_seg hb).comp_continuous (continuous_const.prodMk continuous_id)
    fun _ => ⟨ht, trivial⟩

lemma max_scale (hR : 1 ≤ R) :
    ∃ K χ, Cut K R (R / 8) χ ∧ weight H b * Y χ (w b) ≤ 2 * (b * (C * R ^ 3)) := by
  let J R d := ∫ t in (0 : ℝ)..b, weight H t * demand A R d (w t)
  have fc R d : ContinuousOn (fun t => demand A R d (w t)) (Icc 0 b) := by
    exact continuousOn_const.fun_mul (continuousOn_const.fun_mul (fourth_cont _ (h.cont_seg hb)))
  have est d (hd : d ∈ Ioc 0 (R / 8)) :
      ∃ K χ, Cut K R d χ ∧
        weight H b * Y χ (w b) + J R d ≤ b * (C * R ^ 3) + J R (d / 2) / 2 := by
    obtain ⟨K, χ, c, hi⟩ := h.inequality hR hd
    exact ⟨K, χ, c, integrate hb.1.le (mul_nonneg h.hC (by positivity)) h.hH
      (Y_cont c.compact c.smooth (h.cont_seg hb)) (by simp [h.init, Y]) (fc _ _) (fc _ _)
      fun t ht => hi t ⟨ht.1, ht.2.trans hb.2⟩⟩
  have hA := h.hA
  have bdd : BddAbove (J R '' Ioc 0 (R / 8)) := by
    have ii R d := (wcont (H := H) |>.continuousOn.mul (fc R d)).intervalIntegrable_of_Icc
      (μ := volume) hb.1.le
    -- A crude uniform bound, no inequality needed for this larger integral.
    use J (5 * R) R
    rintro _ ⟨d, ⟨hp, hd⟩, rfl⟩
    refine intervalIntegral.integral_mono_on hb.1.le (ii _ _) (ii _ _) fun t ht => ?_
    unfold weight demand
    rw [fourth_eq, fourth_eq]
    gcongr _ * (_ * (?_ ^ _ * Real.sqrt ?_))
    · linarith
    · exact setIntegral_mono_set
        (((h.slice hb ht).norm.pow 4).continuousOn.integrableOn_compact (isCompact_closedBall ..))
        (.of_forall fun x => pow_nonneg (norm_nonneg _) _)
        (closedBall_subset_closedBall (by unfold radius; linarith)).eventuallyLE
  have hJ d (hd : d ∈ Ioc 0 (R / 8)) : J R d ≤ b * (C * R ^ 3) + J R (d / 2) / 2 := by
    obtain ⟨K, χ, -, hj⟩ := est d hd
    exact le_trans (le_add_of_nonneg_left (by unfold Y weight; positivity)) hj
  obtain ⟨K, χ, c, hj⟩ := est (R / 8) ⟨by positivity, le_rfl⟩
  have hi := fill bdd hJ (d := R / 8 / 2) ⟨by positivity, by linarith⟩
  have hp : 0 ≤ J R (R / 8) :=
    intervalIntegral.integral_nonneg hb.1.le fun _ _ => by
      unfold weight demand fourth l2; positivity
  refine ⟨K, χ, c, ?_⟩
  linear_combination hj + hi / 2 + hp

/-- The estimate at the largest cutoff gives vanishing as R tends to infinity. -/
lemma zero : w b = 0 := by
  funext x
  change w b x = 0
  by_contra hx
  have hw := h.slice hb (right_mem_Icc.mpr hb.1.le)
  let r := ‖x‖ + 1
  let I := ∫ y in B r, ‖w b y‖ ^ 2
  have hI : 0 < I := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun _ => sq_nonneg _)
      ((hw.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall ..))).2 ?_
    exact volume.measure_pos_of_mem_nhds (x := x) (inter_mem
      ((hw.norm.pow 2).isOpen_support.mem_nhds (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)))
      (closedBall_mem_nhds_of_mem (by simp [r])))
  have he : 0 < weight H b := Real.exp_pos _
  have hi : 0 < weight H b * I / (2 * 8 ^ 4) := by positivity
  obtain ⟨R, h₀⟩ := exists_gt (max (max 1 (2 * r)) ((2 * b * C) / (weight H b * I / (2 * 8 ^ 4))))
  rw [max_lt_iff, max_lt_iff] at h₀
  have hl := (div_lt_iff₀ hi).mp h₀.2
  have hR := h₀.1.1.le
  obtain ⟨K, χ, c, hc⟩ := h.max_scale hb hR
  have low : (((R / 8) ^ 2) ^ 2 * I) / 2 ≤ Y χ (w b) := by
    have hs := c.loc_lower hw (p := 2) (by decide)
      (show r ≤ _ by unfold radius; linarith only [h₀.1.2])
    rw [Y, integral_div]
    exact div_le_div_of_nonneg_right hs (by norm_num)
  apply (not_lt.mpr hc)
  calc
    _ = R ^ 3 * (2 * b * C) := by ring
    _ < R ^ 3 * (R * (weight H b * I / (2 * 8 ^ 4))) :=
      mul_lt_mul_of_pos_left hl (by positivity)
    _ = weight H b * ((((R / 8) ^ 2) ^ 2 * I) / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left low he.le

end Localized

end Local

/-- Uniqueness criterion: only the reference solution `v` has a global derivative bound. -/
theorem SolvesClassically.unique [KernelTheory] {ν T E F M : ℝ} {a u p v q}
    (hu : SolvesClassically ν a (Ioo 0 T) u p E)
    (hv : SolvesClassically ν a (Ioo 0 T) v q F) (hν : 0 < ν)
    (hb : ∀ t ∈ Ioo 0 T, ∀ x, ‖v t x‖ ≤ M)
    (hd : ∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ M) :
    EqOn u v (Ioo 0 T) := by
  intro t ht
  obtain ⟨A, C, H, h⟩ := Local.localized hu hv hν ((norm_nonneg _).trans (hb _ ht 0)) hb hd
  exact sub_eq_zero.mp (h.zero ht)

/-! ## The singularity rules out a global solution -/

open scoped FastLp FastSob

lemma decay {a : R3 → R3} (hs : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (is : List (Fin 3)) (K : ℝ) :
    ∃ C > (0 : ℝ), ∀ x, ‖iteratedPartialDeriv is a x‖ ≤ C * (1 + ‖x‖) ^ (-K) := by
  have cc := (contDiff_iteratedPartialDeriv (contDiff_infty.mp hs is.length)
    (m := 0) is (by simp)).continuous
  let f (x : R3) := (1 + ‖x‖) ^ K
  have cf : Continuous f := (continuous_const.add continuous_norm).rpow_const
    (fun x => Or.inl (show 1 + ‖x‖ ≠ 0 by positivity))
  obtain ⟨C, h⟩ := (hasCompactSupport_iteratedPartialDeriv hc
    is).norm.mul_right.exists_bound_of_continuous (cc.norm.mul cf)
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun x => ?_⟩
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact (le_abs_self _).trans ((h x).trans (le_max_right ..))

variable {ν : ℝ}

lemma SolvesClassically.mono {a u p E} {I J : Set ℝ} (hu : SolvesClassically ν a I u p E)
    (h : J ⊆ I) : SolvesClassically ν a J u p E where
  init := hu.init
  cont := hu.cont.mono (prod_mono (insert_subset_insert h) Subset.rfl)
  smooth := hu.smooth.mono (prod_mono h Subset.rfl)
  smooth_p := hu.smooth_p.mono (prod_mono h Subset.rfl)
  solenoidal t ht := hu.solenoidal t (h ht)
  equation t ht := hu.equation t (h ht)
  square_integrable t ht := hu.square_integrable t (h ht)
  energy t ht := hu.energy t (h ht)

lemma SolvesClassically.nonsingular {a u p E} (hu : SolvesClassically ν a (Ioi 0) u p E)
    {T : ℝ} {z : R3} : ¬ SingularSite T z u := by
  intro h
  have hs : Icc 0 T ×ˢ Metric.closedBall z 1 ⊆ insert 0 (Ioi 0) ×ˢ univ :=
    fun _ hx => ⟨hx.1.1.eq_or_lt.imp_left Eq.symm, trivial⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_closedBall ..)).exists_bound_of_continuousOn
    (hu.cont.mono hs)
  obtain ⟨t, ht, -, x, hx, hl⟩ := h 1 zero_lt_one B
  exact hl.not_ge (hB (t, x) ⟨Ioo_subset_Icc_self ht, by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hx.le⟩)

lemma spatial_bounds {T : ℝ} {v : ℝ → Sobolev 3 R3} (hv : ContinuousOn v (Icc 0 T)) :
    ∃ M : ℝ,
      (∀ t ∈ Ioo 0 T, ∀ x, ‖v t x‖ ≤ M) ∧
      ∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  obtain ⟨D, hD, hj⟩ := HartleySpace.jetOn_bound R3 (k := 1) (w := .polynomial 3) le_rfl
  have ub t ht := mul_le_mul_of_nonneg_left (hC t (Ioo_subset_Icc_self ht)) hD.le
  refine ⟨D * C, fun t ht x => (hj _ x trivial).norm_le.trans (ub t ht), fun t ht x => ?_⟩
  exact ((hj (v t) x trivial).fderiv_le zero_lt_one le_rfl).trans (by rw [div_one]; exact ub t ht)

lemma strong_solves {a : Sobolev 3 R3} {v : ℝ → Sobolev 3 R3}
    {T : ℝ} (hT : 0 < T) (hz : v 0 = a) (hv : ContinuousOn v (Icc 0 T))
    {q} (hc : SobolevSolution.ClassicalOn ν 1 (Icc 0 T) (fun t => v t) q) :
    ∃ E, SolvesClassically ν a (Ioo 0 T) (fun t => v t) q E := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (HartleySpace.toL2.continuous.comp_continuousOn hv)
  have hs : Ioo 0 T ⊆ Icc 0 T := Ioo_subset_Icc_self
  refine ⟨B ^ 2, ?_, hc.smooth.continuousOn.mono ?_, hc.smooth.mono (prod_mono hs Subset.rfl),
    hc.smooth_p.mono (prod_mono hs Subset.rfl), fun t ht => hc.div t (hs ht), ?_, ?_, ?_⟩
  · rw [hz]
  · exact prod_mono (insert_subset (left_mem_Icc.mpr hT.le) hs) Subset.rfl
  · intro t ht x
    rw [sub_sub]
    simpa only [one_smul] using (hc.equation t (hs ht) x).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  · intro t _
    exact MemLp.integrable_norm_pow (by norm_num; exact HartleySpace.memLp _) (by decide)
  · intro t ht
    rw [← HartleySpace.norm_toL2_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB t (hs ht)) 2

variable [KernelTheory]

lemma excludes (hν : 0 < ν)
    {a : Sobolev 3 R3} (ha : SobolevSolution.AllOrders a)
    {T : ℝ} {z : R3} {v : ℝ → Sobolev 3 R3}
    (hv : SobolevSolution.IsMaximal ν 1 a T v) (hz : SingularSite T z (fun t => v t)) :
    ¬ ∃ u p E, SolvesClassically ν a (Ioi 0) u p E := by
  rintro ⟨u, p, E, hu⟩
  apply hu.nonsingular
  -- Velocity agrees on (0,T) by uniqueness on any (0,b) for b<T.
  refine hz.congr (fun t ht => ?_)
  obtain ⟨b, htb, hb⟩ := exists_between ht.2
  have hb₀ := ht.1.trans htb
  have hl := EReal.coe_lt_coe hb
  obtain ⟨M, hM, hd⟩ := spatial_bounds (hv.continuous hl)
  obtain ⟨F, hv'⟩ := strong_solves hb₀ hv.init (hv.continuous hl)
    (hv.classical le_rfl hb₀ hl (Or.inr ha))
  exact ((hu.mono Ioo_subset_Ioi_self).unique hv' hν hM hd ⟨ht.1, htb⟩).symm

/-- The classical obstruction at the given stable center. -/
public theorem excludes_of_stable (hν : 0 < ν) {a : Sobolev 3 R3} {C : ℝ}
    (hs : Solenoidal a) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport (a : R3 → R3))
    (ball : StableCascade.StableInH3 ν C a) :
    ¬ ∃ u p E, SolvesClassically ν a (Ioi 0) u p E := by
  obtain ⟨r, hr, e, sing, -⟩ := ball
  have he := sing a hs (by simpa using hr)
  have hv := SobolevSolution.unforced_bridge le_rfl hν 1 hs
  rw [he.lifespan] at hv
  exact excludes hν (SobolevSolution.allOrders_compact ha hc) hv ((he.unique _).mpr rfl)

theorem proof [StableCascade.StableSingularityTheorem] : UnforcedBreakdown := by
  intro ν hν
  obtain ⟨a, _, _, hs, ha, hc, -, -, -, C, -, ball, -⟩ :=
    StableSingularityTheorem.result ν hν 0
  exact ⟨a, ha, hc, decay ha hc, congrFun
    ((solenoidal_iff_coordDivergence (ha.of_le (by simp))).mp hs),
      excludes_of_stable hν hs ha hc ball⟩

end ClassicalBreakdown

end

end OAI.MathematicalPhysics.NavierStokes
