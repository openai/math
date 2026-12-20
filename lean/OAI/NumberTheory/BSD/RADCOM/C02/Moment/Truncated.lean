module
public import OAI.NumberTheory.HeckeWeil.AR.CallLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Truncated exponential moments

Express them in terms of calls. Part of the moment comparison argument.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Moment

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Set Real Filter
open scoped Topology

/-- Exponential truncated on both sides. -/
@[expose] public def ramp (J a b s : ℝ) : ℝ :=
  exp (max a (min s b) / J) - exp (a / J)

namespace ramp

variable {J a b : ℝ}

public lemma nonneg (hJ : 0 < J) (a b s : ℝ) : 0 ≤ ramp J a b s :=
  sub_nonneg.mpr (exp_le_exp.mpr (by gcongr; exact le_max_left ..))

public lemma continuous (J a b : ℝ) : Continuous (ramp J a b) := by
  unfold ramp
  fun_prop

public lemma le (hJ : 0 < J) (h : a ≤ b) (s : ℝ) :
    ramp J a b s ≤ exp (b / J) :=
  (sub_le_self _ (exp_pos _).le).trans
    (exp_le_exp.mpr (by gcongr; exact max_le h (min_le_right ..)))

public lemma norm_le (hJ : 0 < J) (h : a ≤ b) (s : ℝ) :
    ‖ramp J a b s‖ ≤ exp (b / J) :=
  (Real.norm_of_nonneg (nonneg hJ a b s)).trans_le (le hJ h s)

public lemma integrable (hJ : 0 < J) (h : a ≤ b) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (ramp J a b) μ :=
  Integrable.of_bound (continuous ..).aestronglyMeasurable _
    (ae_of_all _ (norm_le hJ h))

public lemma limit (hJ : 0 < J) (s : ℝ) :
    Tendsto (fun n : ℕ => ramp J (-n) n s) atTop (𝓝 (exp (s / J))) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hneg := tendsto_neg_atTop_atBot.comp hn
  have h := tendsto_exp_atBot.comp (hneg.atBot_div_const hJ)
  rw [← sub_zero (exp _)]
  refine (tendsto_const_nhds.sub h).congr' ?_
  filter_upwards [hn.eventually (eventually_ge_atTop s),
    hneg.eventually (eventually_le_atBot s)] with n hs hs'
  change -(n:ℝ) ≤ s at hs'
  rw [ramp, min_eq_left hs, max_eq_right hs']
  rfl

public lemma mul (hJ : 0 < J) (h : a ≤ b) (s t : ℝ) :
    ramp J a b s * ramp J a b t ≤ ramp J (a+a) (b+b) (s+t) := by
  rcases le_total s a with hs|hs
  · rw [ramp, max_eq_left (le_trans (min_le_left ..) hs), sub_self, zero_mul]
    exact nonneg hJ ..
  rcases le_total t a with ht|ht
  · rw [mul_comm, ramp, max_eq_left (le_trans (min_le_left ..) ht), sub_self, zero_mul]
    exact nonneg hJ ..
  let x := min s b
  let y := min t b
  have hx : a ≤ x := le_min hs h
  have hy : a ≤ y := le_min ht h
  have hxy : x + y ≤ min (s+t) (b+b) := le_min
    (add_le_add (min_le_left ..) (min_le_left ..))
    (add_le_add (min_le_right ..) (min_le_right ..))
  unfold ramp
  rw [max_eq_right hx, max_eq_right hy]
  apply le_trans (b := exp ((x+y)/J) - exp ((a+a)/J))
  · rw [add_div, add_div, exp_add, exp_add]
    have h₁ : exp (a/J) ≤ exp (x/J) := by gcongr
    have h₂ : exp (a/J) ≤ exp (y/J) := by gcongr
    linear_combination exp (a/J) * h₁ + exp (a/J) * h₂
  · gcongr
    exact hxy.trans (le_max_right ..)

/-! ## Calculus -/

private def prim (J s t : ℝ) :=
  exp (min s t / J) + exp (t / J) / J * max (s-t) 0

private def kernel (J s t : ℝ) :=
  exp (t / J) / J ^ 2 * max (s-t) 0

private lemma deriv (J s t : ℝ) :
    HasDerivAt (prim J s) (kernel J s t) t := by
  have left (h : t ≤ s) : HasDerivWithinAt (prim J s) (kernel J s t) (Iic s) t := by
    have eq (u : ℝ) (hu : u ≤ s) : prim J s u =
        exp (u/J) + exp (u/J)/J * (s-u) := by
      rw [prim, min_eq_right hu, max_eq_left (sub_nonneg.mpr hu)]
    have d := ((hasDerivAt_id' t).div_const J).exp
    have k := d.add ((d.div_const J).mul ((hasDerivAt_id' t).const_sub s))
    apply HasDerivWithinAt.congr _ eq (eq t h)
    rw [kernel, max_eq_left (sub_nonneg.mpr h)]
    convert k.hasDerivWithinAt using 1
    ring
  have right (h : s ≤ t) : HasDerivWithinAt (prim J s) (kernel J s t) (Ici s) t := by
    have eq (u : ℝ) (hu : s ≤ u) : prim J s u = exp (s/J) := by
      rw [prim, min_eq_left hu, max_eq_right (sub_nonpos.mpr hu), mul_zero, add_zero]
    rw [kernel, max_eq_right (sub_nonpos.mpr h), mul_zero]
    exact (hasDerivWithinAt_const ..).congr eq (eq t h)
  rcases lt_trichotomy t s with h|h|h
  · exact (left h.le).hasDerivAt (Iic_mem_nhds h)
  · exact ((left h.le).union (right h.ge)).hasDerivAt (by simp)
  · exact (right h.le).hasDerivAt (Ici_mem_nhds h)

private lemma formula (J : ℝ) (h : a ≤ b) (s : ℝ) :
    ramp J a b s =
      exp (a/J)/J * max (s-a) 0 - exp (b/J)/J * max (s-b) 0 +
        ∫ t in Ioc a b, kernel J s t := by
  have hc : Continuous (kernel J s) := by unfold kernel; fun_prop
  rw [← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv J s t)
      (hc.intervalIntegrable ..)]
  unfold ramp prim
  rcases le_total a s with ha|ha
  · rw [max_eq_right (le_min ha h), min_eq_right ha]; ring
  · rw [min_eq_left ha, min_eq_left (ha.trans h), max_eq_left ha]; ring

variable {Z : Type*} [WBT Z] [LawTheory Z]

private lemma kernel_int (J a b : ℝ) (x y : Z) :
    Integrable (Function.uncurry (kernel J))
      ((displ x y).prod (volume.restrict (Ioc a b))) := by
  let c := fun t : ℝ => exp (t/J) / J^2
  have hc : Continuous c := by unfold c; fun_prop
  have hi : IntegrableOn c (Ioc a b) :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hj : IntegrableOn (fun t => c t * t) (Ioc a b) :=
    (hc.mul continuous_id').integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have eq : Function.uncurry (kernel J) =
      fun z => max (z.1 * c z.2 - c z.2 * z.2) 0 := by
    funext z
    have hz : 0 ≤ c z.2 := by unfold c; positivity
    change c z.2 * max _ _ = _
    rw [mul_max_of_nonneg _ _ hz, mul_zero, mul_sub, mul_comm _ z.1]
  rw [eq]
  exact (((displ_int x y).mul_prod hi).sub (hj.comp_snd _)).sup (integrable_const 0)

end ramp

/-- Truncated exponential moment of displacement. -/
@[expose] public def part {Z : Type*} [WBT Z] (J a b : ℝ) (x y : Z) : ℝ :=
  ∫ s, ramp J a b s ∂displ x y

/-- The same moment as a functional of the call curve. -/
public def callOp (J a b : ℝ) (C : ℝ → ℝ) : ℝ :=
  exp (a/J)/J * C a - exp (b/J)/J * C b +
    ∫ t in a..b, exp (t/J) / J^2 * C t

variable {J a b : ℝ} {Z : Type*} [WBT Z] [LawTheory Z]

public lemma part_eq (J : ℝ) (h : a ≤ b) (x y : Z) :
    part J a b x y = callOp J a b (call x y) := by
  have i (t : ℝ) : Integrable (fun s => exp (t/J)/J * max (s-t) 0) (displ x y) :=
    (((displ_int x y).sub (integrable_const t)).sup (integrable_const 0)).const_mul _
  have k := ramp.kernel_int J a b x y
  unfold part callOp
  simp_rw [ramp.formula J h]
  rw [integral_add]
  swap; · exact (i a).sub (i b)
  swap; · exact k.integral_prod_left
  rw [integral_sub (i a) (i b),
    integral_integral_swap k, intervalIntegral.integral_of_le h]
  simp only [ramp.kernel, integral_const_mul, ← displ_call, strike]

public lemma continuous_callOp (J a b : ℝ) {X : Type*} [TopologicalSpace X]
    {C : X → ℝ → ℝ} (h : Continuous (Function.uncurry C)) :
    Continuous (fun x => callOp J a b (C x)) := by
  have hc (t : ℝ) : Continuous (fun x => C x t) :=
    h.comp (continuous_id.prodMk continuous_const)
  unfold callOp
  apply ((continuous_const.mul (hc a)).sub (continuous_const.mul (hc b))).add
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (((continuous_snd.div_const _).rexp).div_const _).mul h

public lemma continuous_part (J : ℝ) (h : a ≤ b) :
    Continuous (fun p : Z × Z => part J a b p.1 p.2) := by
  simp_rw [part_eq J h]
  apply continuous_callOp
  exact continuous_call.comp
    ((continuous_fst.fst).prodMk ((continuous_fst.snd).prodMk continuous_snd))

private lemma interval (J a b : ℝ) {C : ℝ → ℝ} (h : Continuous C) :
    IntervalIntegrable (fun t => exp (t/J) / J^2 * C t) volume a b := by
  apply Continuous.intervalIntegrable
  fun_prop

private lemma callOp_add (J a b : ℝ) {C D : ℝ → ℝ} (h : Continuous C) (k : Continuous D) :
    callOp J a b (C + D) = callOp J a b C + callOp J a b D := by
  unfold callOp
  simp_rw [Pi.add_apply, mul_add]
  rw [intervalIntegral.integral_add (interval J a b h) (interval J a b k)]
  ring

private lemma callOp_smul (J a b c : ℝ) (C : ℝ → ℝ) :
    callOp J a b (c • C) = c * callOp J a b C := by
  unfold callOp
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  rw [intervalIntegral.integral_const_mul]
  ring

public lemma callOp_combo (J a b c d : ℝ) {C D : ℝ → ℝ}
    (h : Continuous C) (k : Continuous D) :
    callOp J a b (fun t => c * C t + d * D t) =
      c * callOp J a b C + d * callOp J a b D := by
  change callOp J a b (c • C + d • D) = _
  rw [callOp_add, callOp_smul, callOp_smul]
  · exact h.const_smul _
  · exact k.const_smul _

omit [LawTheory Z] in
public lemma part_nonneg (hJ : 0 < J) (a b : ℝ) (x y : Z) :
    0 ≤ part J a b x y :=
  integral_nonneg (ramp.nonneg hJ a b)

public lemma part_le (hJ : 0 < J) (h : a ≤ b) {x y : Z} {Q : ℝ}
    (k : ∀ t, call x y t ≤ J * exp (-t/J) * Q) :
    part J a b x y ≤ (1 + (b-a)/J)*Q := by
  have aux (t : ℝ) : exp (t/J) / J * call x y t ≤ Q := by
    refine (mul_le_mul_of_nonneg_left (k t) (by positivity : 0 ≤ exp (t/J) / J)).trans_eq ?_
    rw [neg_div, exp_neg]
    field_simp
  rw [part_eq J h, callOp]
  have hc : Continuous (call x y) :=
    continuous_call.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have si : (∫ t in a..b, exp (t/J) / J^2 * call x y t) ≤ ∫ _ in a..b, Q/J := by
    refine intervalIntegral.integral_mono h (interval J a b hc) intervalIntegrable_const ?_
    intro t
    linear_combination (1/J) * aux t
  rw [intervalIntegral.integral_const, smul_eq_mul] at si
  linear_combination aux a + exp (b/J) / J * call_nonneg x y b + si

/-! ## Fatou -/

public lemma fatou_le {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {f : ℝ → ℝ} {g : ι → ℝ → ℝ} {μ : Measure ℝ} {C : ℝ}
    (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (lim : ∀ t, Tendsto (fun i => g i t) l (𝓝 (f t)))
    (hn : ∀ i t, 0 ≤ g i t)
    (bound : ∃ᶠ i in l, Integrable (g i) μ ∧ ∫ t, g i t ∂μ ≤ C) :
    Integrable f μ ∧ ∫ t, f t ∂μ ≤ C := by
  have hC : 0 ≤ C := by
    obtain ⟨i,_,le⟩ := bound.exists
    exact (integral_nonneg (hn i)).trans le
  have fn : 0 ≤ᵐ[μ] f := ae_of_all _ fun t =>
    ge_of_tendsto' (lim t) (fun i => hn i t)
  have hlim (t : ℝ) := (ENNReal.tendsto_ofReal (lim t)).liminf_eq
  have h : (∫⁻ t, ENNReal.ofReal (f t) ∂μ) ≤ ENNReal.ofReal C := by
    simp_rw [← hlim]
    refine (lintegral_liminf_le (fun i => (hg i).measurable.ennreal_ofReal)).trans ?_
    refine liminf_le_of_frequently_le (bound.mono ?_)
    rintro i ⟨hi,le⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (hn i))]
    exact ENNReal.ofReal_le_ofReal le
  have hi := (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable fn).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  rw [← ofReal_integral_eq_lintegral_ofReal hi fn, ENNReal.ofReal_le_ofReal_iff hC] at h
  exact ⟨hi,h⟩

public lemma mgf_of_part_le (hJ : 0 < J) {x y : Z} {Q : ℝ}
    (h : ∀ a b, a ≤ b → part J a b x y ≤ Q) :
    Integrable (fun t => exp (t/J)) (displ x y) ∧
      (∫ t, exp (t/J) ∂(displ x y)) ≤ Q := by
  refine fatou_le (by fun_prop) (fun _ => ramp.continuous ..) (ramp.limit hJ)
    (fun _ => ramp.nonneg hJ _ _) (Frequently.of_forall (fun n => ?_))
  have hn : -(n:ℝ) ≤ n := neg_le_self (Nat.cast_nonneg _)
  exact ⟨ramp.integrable hJ hn _, h _ _ hn⟩

end OAI.NumberTheory.BSD.RADCOM.Moment
