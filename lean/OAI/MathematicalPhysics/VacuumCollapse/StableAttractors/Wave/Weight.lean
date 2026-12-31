module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# An exponential-weight estimate

Scalar Volterra inequality used to prove linear and nonlinear evolution estimates
and Picard contraction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Weight

set_option autoImplicit false

open Real Set MeasureTheory

variable {A B N R K L e : ℝ}

/-- Parametrize an unoriented interval by distance from the base endpoint. -/
public lemma radial (f : ℝ → ℝ) (r t : ℝ) :
    (∫ p in uIcc r t, f |p-r|) = ∫ x in (0 : ℝ)..|t-r|, f x := /-impl-/ by
  rw [uIcc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (inf_le_sup)]
  rcases le_total r t with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h),
      ← sub_self r, ← intervalIntegral.integral_comp_sub_right]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h]
    exact fun x hx => congrArg f (abs_of_nonneg (sub_nonneg.mpr hx.1))
  · rw [min_eq_right h, max_eq_left h, abs_sub_comm t r, abs_of_nonneg (sub_nonneg.mpr h),
      ← sub_self r, ← intervalIntegral.integral_comp_sub_left]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h]
    exact fun x hx => congrArg f ((abs_sub_comm x r).trans (abs_of_nonneg (sub_nonneg.mpr hx.2)))

/-- Mass of an exponential on an unoriented interval. -/
public theorem integral_exp_abs (k r t : ℝ) :
    k * (∫ p in uIcc r t, exp (k * |p-r|)) = exp (k*|t-r|) - 1 := /-impl-/ by
  rw [radial (fun x => exp (k*x)), ← intervalIntegral.integral_const_mul]
  have hd (x : ℝ) : HasDerivAt (fun y => exp (k*y)) (k * exp (k*x)) x := by
    rw [mul_comm]
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul k).exp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), mul_zero, exp_zero]

-- begin internal

private lemma segment {p r t : ℝ} (hp : p ∈ uIcc r t) : |t-p| + |p-r| = |t-r| := by
  have h (a b : ℝ) (hl : a ≤ p) (hu : p ≤ b) : |b-p| + |p-a| = |b-a| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hu), abs_of_nonneg (sub_nonneg.mpr hl),
      abs_of_nonneg (sub_nonneg.mpr (hl.trans hu)), sub_add_sub_cancel]
  rcases mem_uIcc.mp hp with ⟨l, u⟩ | ⟨l, u⟩
  · exact h _ _ l u
  · rw [abs_sub_comm t p, abs_sub_comm p r, add_comm, h _ _ l u, abs_sub_comm]

private theorem integral_bound (a d n r t : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) (hn : 0 ≤ n) :
    (a*d + n) * (∫ p in uIcc r t, exp (-a*|p-t|)) ≤ d + n*|t-r| := by
  let m := ∫ p in uIcc r t, exp (-a*|p-t|)
  have h : a * m ≤ 1 := by
    have e := integral_exp_abs (-a) t r
    rw [uIcc_comm, neg_mul] at e
    linarith only [e, exp_pos (-a*|r-t|)]
  have hm : m ≤ |t-r| := by
    unfold m
    refine (setIntegral_mono_on
      ((by fun_prop : Continuous _).continuousOn.integrableOn_compact isCompact_uIcc)
      (integrableOn_const isCompact_uIcc.measure_lt_top.ne)
      measurableSet_uIcc (fun p _ => exp_le_one_iff.mpr ?_)).trans ?_
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (abs_nonneg _)
    · rw [setIntegral_const, volume_real_interval, smul_eq_mul, mul_one]
  rw [add_mul, mul_right_comm a d]
  exact add_le_add (mul_le_of_le_one_left hd h) (by gcongr)

private theorem kernel {r t D : ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f (uIcc r t))
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hn : 0 ≤ N) (hd : 0 ≤ D)
    (hl : K + 4*A*B ≤ L)
    (he : ∀ p ∈ uIcc r t, f p ≤ (B*D+N) * exp (L*|p-r|)) :
    (∫ p in uIcc r t, A * exp (K*|t-p|) * f p) ≤ (D/4 + A*N*|t-r|) * exp (L*|t-r|) := by
  have hk : 0 ≤ L-K := by linarith only [hl, mul_nonneg ha hb]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (integral_bound (L-K) (D/4) (A*N) r t hk (by positivity) (by positivity)) (exp_pos _).le)
  rw [← integral_const_mul, ← integral_mul_const]
  refine setIntegral_mono_on
    (hf.continuousOn_mul (by fun_prop) isCompact_uIcc)
    ((by fun_prop : Continuous _).continuousOn.integrableOn_compact isCompact_uIcc)
    measurableSet_uIcc (fun p hp => ?_)
  have wt : exp (K*|t-p|) * exp (L*|p-r|) =
      exp (-(L-K)*|p-t|) * exp (L*|t-r|) := by
    rw [← exp_add, ← exp_add, ← segment hp, abs_sub_comm p t]
    congr 1
    ring
  refine (mul_le_mul_of_nonneg_left (he p hp) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, wt, ← mul_assoc]
  have h : A*(B*D+N) ≤ (L-K)*(D/4) + A*N := by
    linarith only [mul_le_mul_of_nonneg_right hl hd]
  gcongr

-- end internal

/-- Absorption for a convolution inequality with feedback coefficient B.

Input cost is `R`. The source carries two independent exponential-envelope
errors, one charged to interval length (`N`), one reduced by a factor of two
(`e`). This makes the same bound work for energy estimates, tame bounds on
short intervals, and fixed point arguments (choose L large for contraction).
-/
public theorem weighted {I : Set ℝ} {r : ℝ} {y f : ℝ → ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hn : 0 ≤ N) (hR : 0 ≤ R) (he : 0 ≤ e)
    (hl : K + 4*A*B ≤ L)
    (ho : OrdConnected I) (hr : r ∈ I)
    (hy : ContinuousOn y I) (h0 : ∀ t ∈ I, 0 ≤ y t)
    (hf : IntegrableOn f I)
    (h : ∀ t ∈ I, y t ≤ A * exp (K*|t-r|) * R +
        ∫ p in uIcc r t, A * exp (K*|t-p|) * f p)
    (error : ∀ t ∈ I, f t ≤ B * y t + (N + B*e)*exp (L*|t-r|)) :
    ∀ t ∈ I, y t ≤ (2*A*(R + N*|t-r|) + e/2) * exp (L*|t-r|) := /-impl-/ by
  intro t ht
  -- At the point v of maximum weighted y, absorb the y term.
  have s := ho.uIcc_subset hr ht
  have cw : ContinuousOn (fun v => y v / exp (L*|v-r|)) (uIcc r t) :=
    (hy.mono s).div (by fun_prop) (fun _ _ => (exp_pos _).ne')
  obtain ⟨v, hv, hm⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc cw
  let d := y v / exp (L*|v-r|)
  have hd : 0 ≤ d := div_nonneg (h0 v (s hv)) (exp_pos _).le
  have hd' (p) (hp : p ∈ uIcc r t) : y p ≤ d * exp (L*|p-r|) :=
    (div_le_iff₀ (exp_pos _)).mp (hm hp)
  have ker : ∀ p ∈ uIcc r v, f p ≤ (B*(d+e)+N) * exp (L*|p-r|) := by
    intro p hp
    have hp' := uIcc_subset_uIcc_left hv hp
    refine (error p (s hp')).trans ?_
    calc
      _ ≤ B * (d * exp (L*|p-r|)) + _ :=
        add_le_add (mul_le_mul_of_nonneg_left (hd' p hp') hb) le_rfl
      _ = _ := by ring
  have hbnd : d ≤ A*R + ((d+e)/4 + A*N*|v-r|) := by
    apply (div_le_iff₀ (exp_pos _)).mpr
    refine (h v (s hv)).trans ?_
    rw [add_mul, mul_right_comm A]
    refine add_le_add ?_
      (kernel (hf.mono_set (ho.uIcc_subset hr (s hv))) ha hb hn (add_nonneg hd he) hl ker)
    gcongr; linarith only [hl, mul_nonneg ha hb]
  refine (hd' t right_mem_uIcc).trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  linarith only [hd, hbnd,
    mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hv) (mul_nonneg ha hn)]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Weight
