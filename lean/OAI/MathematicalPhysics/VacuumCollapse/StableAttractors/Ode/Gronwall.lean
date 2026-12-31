module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus -- internal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun -- internal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv -- internal
import Mathlib.Analysis.ODE.Gronwall

-- internal

/-!
# Gronwall inequalities

No assumption on the order of s and t (except in the signed version
`gronwall_deriv`). "Unsigned" integral over the interval between s and t
written using `uIcc`. Coefficients only need be integrable.

Proof by integrating factor applied to a suitable absolutely continuous
majorant (`gronwall`), or directly via FTC then integrating factor
(`gronwall_deriv`).
-/

public noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode

set_option autoImplicit false

open Filter Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s t : ℝ} {a b : ℝ → ℝ}

-- begin internal

open Real (exp)

private theorem exp_ac {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f s t) :
    AbsolutelyContinuousOnInterval (fun x => exp (f x)) s t := by
  obtain ⟨K, h⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hf.continuousOn)
    Real.contDiff_exp.locallyLipschitz.locallyLipschitzOn
  unfold AbsolutelyContinuousOnInterval at hf ⊢
  have ht := Tendsto.const_mul (K : ℝ) hf
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg)
    ?_ ht
  rw [eventually_inf_principal]
  filter_upwards with z hz
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => h.dist_le_mul _ (mem_image_of_mem _ (hz.1 i hi).1)
    _ (mem_image_of_mem _ (hz.1 i hi).2)

private def factor (a : ℝ → ℝ) (t r : ℝ) : ℝ := exp (-(∫ u in t..r, a u))

private theorem factor_eq (a : ℝ → ℝ) (t r : ℝ) :
    factor a t r = exp (∫ u in r..t, a u) := by
  unfold factor
  rw [← intervalIntegral.integral_symm]

private theorem factor_ac (ha : IntervalIntegrable a volume s t) :
    AbsolutelyContinuousOnInterval (factor a t) s t :=
  exp_ac (ha.absolutelyContinuousOnInterval_intervalIntegral right_mem_uIcc).neg

private def base (g : ℝ → ℝ) (c s r : ℝ) := c + ∫ u in s..r, g u

private theorem base_ac {g : ℝ → ℝ} (hg : IntervalIntegrable g volume s t) (c : ℝ) :
    AbsolutelyContinuousOnInterval (base g c s) s t :=
  (contDiffOn_const (𝕜 := ℝ) (n := 1)).absolutelyContinuousOnInterval.add
    (hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)

private theorem identity {g : ℝ → ℝ} (ha : IntervalIntegrable a volume s t)
    (hg : IntervalIntegrable g volume s t) (c : ℝ) :
    base g c s t - c * factor a t s =
      ∫ r in s..t, factor a t r * (g r - a r * base g c s r) := by
  have h := ((base_ac hg c).mul (factor_ac ha)).integral_deriv_eq_sub
  rw [Pi.mul_apply, Pi.mul_apply, show factor a t t = 1 by simp [factor], mul_one,
    show base g c s s = c by simp [base]] at h
  rw [← h]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ha.ae_hasDerivAt_integral, hg.ae_hasDerivAt_integral]
    with r ha hg hr
  have hr' := uIoc_subset_uIcc hr
  have hd : HasDerivAt (base g c s) (g r) r := (hg hr' s left_mem_uIcc).const_add c
  have he : HasDerivAt (factor a t) (factor a t r * -a r) r := (ha hr' t right_mem_uIcc).neg.exp
  exact (hd.mul he).deriv.trans (by ring)

private theorem oriented (s t : ℝ) :
    ∃ σ : ℝ, ∀ (f : ℝ → ℝ) r, r ∈ uIcc s t →
      (∫ u in s..r, σ * f u) = ∫ u in uIcc s r, f u := by
  rcases le_total s t with h | h
  · rw [uIcc_of_le h]
    refine ⟨1, fun f r hr => ?_⟩
    rw [uIcc_of_le hr.1, intervalIntegral.integral_const_mul, one_mul,
      intervalIntegral.integral_of_le hr.1, integral_Icc_eq_integral_Ioc]
  · rw [uIcc_of_ge h]
    refine ⟨-1, fun f r hr => ?_⟩
    rw [uIcc_of_ge hr.2, intervalIntegral.integral_const_mul, neg_one_mul,
      ← intervalIntegral.integral_symm, intervalIntegral.integral_of_le hr.2,
      integral_Icc_eq_integral_Ioc]

-- end internal

/-- Integral Gronwall (integrable coefficient). -/
theorem gronwall {c : ℝ} {f : ℝ → ℝ}
    (ha : IntervalIntegrable a volume s t)
    (ha0 : ∀ r ∈ uIcc s t, 0 ≤ a r)
    (hf : ContinuousOn f (uIcc s t))
    (h : ∀ r ∈ uIcc s t, f r ≤ c + ∫ u in uIcc s r, a u * f u) :
    f t ≤ c * Real.exp (∫ r in uIcc s t, a r) := /-impl-/ by
  obtain ⟨σ, hσ⟩ := oriented s t
  let A r := σ * a r
  let g r := σ * (a r * f r)
  have hA : IntervalIntegrable A volume s t := ha.const_mul _
  have hg : IntervalIntegrable g volume s t := (ha.mul_continuousOn hf).const_mul _
  have hf' (r) (hr : r ∈ uIcc s t) : f r ≤ base g c s r := by
    rw [base, hσ _ r hr]
    exact h r hr
  refine (hf' _ right_mem_uIcc).trans ?_
  rw [← hσ a t right_mem_uIcc, ← factor_eq A t s, ← sub_nonpos, identity hA hg]
  have e (r) : factor A t r * (g r - A r * base g c s r) =
      σ * ((factor A t r * a r) * (f r - base g c s r)) := by
    unfold g A
    ring
  simp_rw [e]
  rw [hσ _ t right_mem_uIcc]
  exact setIntegral_nonpos measurableSet_uIcc fun r hr =>
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos _).le (ha0 r hr))
      (sub_nonpos.mpr (hf' _ hr))

omit [NormedSpace ℝ E] in
theorem integrable_absInterval {f : ℝ → E} (hf : IntervalIntegrable f volume s t) :
    IntegrableOn f (uIcc s t) := /-impl-/ by
  rwa [← intervalIntegrable_iff']

theorem ftc_uIcc [CompleteSpace E] {f f' : ℝ → E}
    (hf : ∀ r ∈ uIcc s t, HasDerivWithinAt f (f' r) (uIcc s t) r)
    (hf' : IntervalIntegrable f' volume s t) :
    (∫ r in s..t, f' r) = f t - f s := /-impl-/ by
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (fun r hr => (hf r hr).continuousWithinAt) ?_ hf'
  exact fun r hr => ((hf r (Ioo_subset_Icc_self hr)).hasDerivAt
    (Icc_mem_nhds hr.1 hr.2)).hasDerivWithinAt

theorem norm_integral_absInterval (f : ℝ → E) (s t : ℝ) :
    ‖∫ r in s..t, f r‖ ≤ ∫ r in uIcc s t, ‖f r‖ := /-impl-/ by
  rw [← Icc_min_max, integral_Icc_eq_integral_Ioc]
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc

theorem norm_integral_le_absInterval {f : ℝ → E} (ha : IntervalIntegrable a volume s t)
    (h : ∀ r ∈ uIcc s t, ‖f r‖ ≤ a r) :
    ‖∫ r in s..t, f r‖ ≤ ∫ r in uIcc s t, a r := /-impl-/
  (norm_integral_absInterval ..).trans (integral_mono_of_nonneg
    (.of_forall fun _ => norm_nonneg _) (integrable_absInterval ha)
    ((ae_restrict_mem measurableSet_uIcc).mono h))

theorem absInterval_mono (ha : IntervalIntegrable a volume s t)
    (ha0 : ∀ r ∈ uIcc s t, 0 ≤ a r)
    {u v : ℝ} (hu : u ∈ uIcc s t) (hv : v ∈ uIcc s t) :
    (∫ r in uIcc u v, a r) ≤ ∫ r in uIcc s t, a r := /-impl-/
  setIntegral_mono_set (integrable_absInterval ha) ((ae_restrict_mem measurableSet_uIcc).mono ha0)
    (.of_forall (uIcc_subset_uIcc hu hv))

/-- Norm bound from a differential inequality. -/
theorem gronwall_norm [CompleteSpace E] {f f' : ℝ → E}
    (hf : ∀ r ∈ uIcc s t, HasDerivWithinAt f (f' r) (uIcc s t) r)
    (hf' : IntervalIntegrable f' volume s t)
    (ha : IntervalIntegrable a volume s t)
    (ha0 : ∀ r ∈ uIcc s t, 0 ≤ a r)
    (hb : IntervalIntegrable b volume s t)
    (hb0 : ∀ r ∈ uIcc s t, 0 ≤ b r)
    (h : ∀ r ∈ uIcc s t, ‖f' r‖ ≤ a r * ‖f r‖ + b r) :
    ‖f t‖ ≤ (‖f s‖ + ∫ r in uIcc s t, b r) * Real.exp (∫ r in uIcc s t, a r) := /-impl-/ by
  have hc : ContinuousOn (fun r => ‖f r‖) (uIcc s t) :=
    fun r hr => (hf r hr).continuousWithinAt.norm
  apply gronwall ha ha0 hc
  intro r hr
  have hs := uIcc_subset_uIcc_left hr
  rw [add_assoc, add_comm (∫ u in uIcc s t, b u)]
  refine (norm_le_insert (f s) (f r)).trans (add_le_add le_rfl ?_)
  rw [norm_sub_rev, ← ftc_uIcc (fun u hu => (hf u (hs hu)).mono hs) (hf'.mono_set hs)]
  refine le_trans ?_ (add_le_add le_rfl (absInterval_mono hb hb0 left_mem_uIcc hr))
  have ia := (ha.mul_continuousOn hc).mono_set hs
  have ib := hb.mono_set hs
  rw [← integral_add (integrable_absInterval ia) (integrable_absInterval ib)]
  exact norm_integral_le_absInterval (ia.add ib) (fun u hu => h u (hs hu))

/-- Scalar differential inequality (signed coefficient). -/
theorem gronwall_deriv {f f' : ℝ → ℝ} (hst : s ≤ t)
    (hf : ∀ r ∈ Icc s t, HasDerivWithinAt f (f' r) (Icc s t) r)
    (hf' : IntervalIntegrable f' volume s t)
    (ha : IntervalIntegrable a volume s t)
    (hb : IntervalIntegrable b volume s t)
    (h : ∀ r ∈ Icc s t, f' r ≤ a r * f r + b r) :
    f t ≤ f s * Real.exp (∫ r in s..t, a r) +
      ∫ r in s..t, Real.exp (∫ u in r..t, a u) * b r := /-impl-/ by
  rw [← uIcc_of_le hst] at hf h
  have he (r) (hr : r ∈ uIcc s t) : base f' (f s) s r = f r := by
    have hs := uIcc_subset_uIcc_left hr
    rw [base, ftc_uIcc (fun u hu => (hf u (hs hu)).mono hs) (hf'.mono_set hs), add_sub_cancel]
  simp_rw [← factor_eq]
  rw [← he t right_mem_uIcc, ← sub_le_iff_le_add', identity ha hf']
  have hc := (factor_ac ha).continuousOn
  apply intervalIntegral.integral_mono_on hst
    ((hf'.sub (ha.mul_continuousOn (base_ac hf' _).continuousOn)).continuousOn_mul hc)
    (hb.continuousOn_mul hc)
  intro r hr
  have hr := Icc_subset_uIcc hr
  rw [he r hr]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (h r hr)) (Real.exp_pos _).le

/-- Constant-coefficient norm growth bound; no derivative integrability needed.
Reduce to Mathlib's Gronwall on [0,1] by affine reparametrization. -/
theorem gronwall_const_within (f : ℝ → E) {K : ℝ}
    (h : ∀ u ∈ uIcc s t, ∃ d, HasDerivWithinAt f d (uIcc s t) u ∧ ‖d‖ ≤ K * ‖f u‖) :
    ‖f t‖ ≤ Real.exp (K * |t - s|) * ‖f s‖ := /-impl-/ by
  let l (x : ℝ) := AffineMap.lineMap s t x
  have m : MapsTo l (Icc 0 1) (uIcc s t) :=
    fun _ hx => (convex_Icc ..).lineMap_mem left_mem_uIcc right_mem_uIcc hx
  have a (x) (hx : x ∈ Icc (0 : ℝ) 1) :
      ∃ d, HasDerivWithinAt (f ∘ l) d (Icc 0 1) x ∧ ‖d‖ ≤ K * |t - s| * ‖(f ∘ l) x‖ := by
    obtain ⟨d, p, b⟩ := h (l x) (m hx)
    refine ⟨_, p.scomp x AffineMap.hasDerivAt_lineMap.hasDerivWithinAt m, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, mul_comm K, mul_assoc]
    exact mul_le_mul_of_nonneg_left b (abs_nonneg _)
  choose! d p b using a
  have c := norm_le_gronwallBound_of_norm_deriv_right_le (f' := d) (ε := 0) (K := K * |t - s|)
    (fun x hx => (p x hx).continuousWithinAt)
    (fun x hx => (p x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)) le_rfl
    (fun x hx => by rw [add_zero]; exact b x (Ico_subset_Icc_self hx)) 1
    (right_mem_Icc.mpr zero_le_one)
  rw [mul_comm]
  simpa [gronwallBound_ε0, l] using c

/-- Constant-coefficient norm growth bound with ordinary derivatives. -/
theorem gronwall_const (f : ℝ → E) {K : ℝ}
    (h : ∀ u ∈ uIcc s t, ∃ d, HasDerivAt f d u ∧ ‖d‖ ≤ K * ‖f u‖) :
    ‖f t‖ ≤ Real.exp (K * |t - s|) * ‖f s‖ := /-impl-/ by
  refine gronwall_const_within f fun u hu => ?_
  obtain ⟨d, p, b⟩ := h u hu
  exact ⟨d, p.hasDerivWithinAt, b⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode
