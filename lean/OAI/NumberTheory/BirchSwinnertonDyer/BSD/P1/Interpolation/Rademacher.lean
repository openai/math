module

public import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

namespace Interpolation

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {ι Ω : Type} [MeasurableSpace Ω]

namespace Coin

structure Family (μ : Measure Ω) (d : ι → ℝ) where
  term : ι → Ω → ℝ
  meas (i) : Measurable (term i)
  abs (i w) : |term i w| = |d i|
  mean (i) : ∫ w, term i w ∂μ = 0
  mgf (i) (z : ℂ) : complexMGF (term i) μ z = Complex.cosh (z * d i)
  indep : iIndepFun term μ

lemma exists_family (d : ι → ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω),
      IsProbabilityMeasure μ ∧ Nonempty (Family μ d) := by
  let p : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
  obtain ⟨Ω,m,μ,S,hS,hlaw,hi,hμ⟩ := exists_iid ι Ber(true, false, p)
  let f i (x : Bool) := if x then d i else -d i
  have hf i : Measurable (f i) := measurable_of_finite _
  refine ⟨Ω,m,μ,hμ,⟨fun i => f i ∘ S i,fun i => (hf i).comp (hS i),
    ?_,?_,?_, hi.comp f hf⟩⟩
  · intro i w; simp only [Function.comp_apply, f]; split <;> simp
  · intro i
    rw [(hlaw i).integral_comp (hf i).aestronglyMeasurable, integral_bernoulliMeasure]
    simp [f,p]; ring
  · intro i z
    let g x := Complex.exp (z * f i x)
    change ∫ w, (g ∘ S i) w ∂μ = _
    rw [(hlaw i).integral_comp (measurable_of_finite g).aestronglyMeasurable,
      integral_bernoulliMeasure]
    simp [f,p,g,Complex.real_smul,Complex.cosh]
    ring

variable {μ : Measure Ω} {d : ι → ℝ}

lemma mgf_add {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (hi : IndepFun X Y μ) (z : ℂ) :
    complexMGF (X + Y) μ z = complexMGF X μ z * complexMGF Y μ z := by
  have he : Measurable (fun t : ℝ => Complex.exp (z*t)) := by fun_prop
  simp only [complexMGF, Pi.add_apply, Complex.ofReal_add, mul_add, Complex.exp_add]
  exact (hi.comp he he).integral_fun_mul_eq_mul_integral
    (he.comp hx).aestronglyMeasurable (he.comp hy).aestronglyMeasurable

namespace Family
variable (r : Family μ d)

def front (s : Finset ι) := ∑ i ∈ s, r.term i

lemma front_meas (s) : Measurable (r.front s) := by
  rw [front,Finset.sum_fn]
  exact Finset.measurable_sum _ (fun i _ => r.meas i)

lemma front_mgf [IsProbabilityMeasure μ] (s : Finset ι) (z : ℂ) :
    complexMGF (r.front s) μ z = ∏ i ∈ s, Complex.cosh (z * d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [front,complexMGF]
  | insert i s hi ih =>
    have hei : IndepFun (r.term i) (r.front s) μ :=
      (r.indep.indepFun_finsetSum_of_notMem r.meas hi).symm
    rw [show r.front (insert i s) = r.term i + r.front s from Finset.sum_insert hi,
      mgf_add (r.meas i) (r.front_meas _) hei, r.mgf, ih, Finset.prod_insert hi]

abbrev seen (I : Set ι) : MeasurableSpace Ω :=
  ⨆ i ∈ I, MeasurableSpace.comap (r.term i) inferInstance

lemma front_seen {s : Finset ι} {I : Set ι} (h : (s : Set ι) ⊆ I) :
    Measurable[r.seen I] (r.front s) := by
  rw [front,Finset.sum_fn]
  exact Finset.measurable_sum _ (fun i hi => .of_comap_le (le_iSup₂_of_le i (h hi) le_rfl))

lemma front_indep {s : Finset ι} {v : ℕ → Finset ι} {Y : Ω → ℝ}
    (hv : ∀ n, (v n : Set ι) ⊆ (s : Set ι)ᶜ)
    (hy : ∀ᵐ w ∂μ, Tendsto (fun n => r.front (v n) w) atTop (𝓝 (Y w))) :
    IndepFun (r.front s) Y μ := by
  let Z w := limsup (fun n => r.front (v n) w) atTop
  have hz : Measurable[r.seen (s : Set ι)ᶜ] Z := .limsup fun n => r.front_seen (hv n)
  have hi : Indep (r.seen s) (r.seen (s : Set ι)ᶜ) μ :=
    indep_iSup_of_disjoint (fun i => (r.meas i).comap_le) r.indep.iIndep disjoint_compl_right
  have h : IndepFun (r.front s) Z μ :=
    indep_of_indep_of_le_right
      (indep_of_indep_of_le_left hi (r.front_seen le_rfl).comap_le) hz.comap_le
  exact h.congr .rfl (hy.mono fun _ hw => hw.limsup_eq)

variable [IsProbabilityMeasure μ]

lemma mem (i : ι) : MemLp (r.term i) 2 μ :=
  .of_bound (r.meas i).aestronglyMeasurable |d i| (.of_forall fun w => by
    rw [Real.norm_eq_abs,r.abs])

def step (i : ι) : Lp ℝ 2 μ := (r.mem i).toLp _

lemma recover (i : ι) : (r.step i : Ω → ℝ) =ᵐ[μ] r.term i := (r.mem i).coeFn_toLp

lemma step_sq (s : Finset ι) :
    ‖∑ i ∈ s, r.step i‖ ^ 2 = ∑ i ∈ s, d i ^ 2 := by
  have cross (i j : ι) : inner ℝ (r.step i) (r.step j) =
      ∫ w, r.term i w * r.term j w ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [r.recover i,r.recover j] with w hi hj
    simp [hi,hj,mul_comm]
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [inner_sum,Finset.sum_eq_single_of_mem i hi,cross]
  · simp_rw [← sq, ← sq_abs (r.term i _), r.abs, sq_abs]
    simp
  · intro j _ hij
    rw [cross,(r.indep.indepFun hij.symm).integral_fun_mul_eq_mul_integral
      (r.meas i).aestronglyMeasurable (r.meas j).aestronglyMeasurable,
      r.mean,zero_mul]

lemma limit [Countable ι] (hd : Summable fun i => d i ^ 2) :
    ∃ (X : Lp ℝ 2 μ) (u : ℕ → Finset ι),
      ‖X‖ = Real.sqrt (∑' i, d i ^ 2) ∧ Tendsto u atTop atTop ∧
      ∀ᵐ w ∂μ, Tendsto (fun n => r.front (u n) w) atTop (𝓝 (X w)) := by
  have hs : Summable r.step := by
    refine summable_iff_vanishing_norm.mpr (fun ε hε => ?_)
    obtain ⟨s,h⟩ := summable_iff_vanishing_norm.mp hd (ε^2) (by positivity)
    exact ⟨s,fun t ht => lt_of_pow_lt_pow_left₀ 2 hε.le (by
      rw [r.step_sq]; exact lt_of_le_of_lt (le_abs_self _) (h t ht))⟩
  have hsq : ‖∑' i, r.step i‖ ^ 2 = ∑' i, d i ^ 2 :=
    tendsto_nhds_unique_of_eventuallyEq (hs.hasSum.norm.pow 2) hd.hasSum (.of_forall r.step_sq)
  have ht := tendstoInMeasure_of_tendsto_Lp hs.hasSum
  have ht' : TendstoInMeasure μ r.front atTop (∑' i, r.step i : Lp ℝ 2 μ) := by
    refine ht.congr (fun s => (Lp.coeFn_finsetSum ..).trans ?_) .rfl
    filter_upwards [ae_all_iff.mpr r.recover] with w hw
    simp [front,hw]
  obtain ⟨u,hu,h⟩ := ht'.exists_seq_tendsto_ae'
  exact ⟨_,u,by rw [← hsq,Real.sqrt_sq (norm_nonneg _)],hu,h⟩

end Family
end Coin

/-- Output of Rademacher sums; `M` is the majorization function for products of coshes. -/
public structure CoinLaw (d : ι → ℝ) (M : ℝ → ℝ) (μ : Measure Ω) (X : Ω → ℝ) : Prop where
  meas : Measurable X
  integrable : Integrable X μ
  abs_le : ∫ w, |X w| ∂μ ≤ Real.sqrt (∑' i, d i ^ 2)
  moments (t : ℝ) :
    Integrable (fun w => Real.exp (t * X w)) μ ∧ ∫ w, Real.exp (t * X w) ∂μ ≤ M t
  factor (s : Finset ι) : ∃ G : ℂ → ℂ, (∀ z, AnalyticAt ℂ G z) ∧
    complexMGF X μ = fun z => (∏ i ∈ s, Complex.cosh (z * d i)) * G z

namespace Coin.Family

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ι → ℝ} {M : ℝ → ℝ}
variable (r : Family μ d)

open Real

lemma front_exp (s : Finset ι) (t : ℝ) :
    Integrable (fun w => exp (t * r.front s w)) μ ∧
    ∫ w, exp (t * r.front s w) ∂μ = ∏ i ∈ s, cosh (t * d i) := by
  have h := r.front_mgf s (t : ℂ)
  rw [complexMGF_ofReal, ProbabilityTheory.mgf] at h
  norm_cast at h
  refine ⟨?_,h⟩
  by_contra hn
  rw [integral_undef hn] at h
  exact (Finset.prod_pos fun _ _ => Real.cosh_pos _).ne h

variable (hM : ∀ (s : Finset ι) t, ∏ i ∈ s, cosh (t * d i) ≤ M t)
include hM

lemma fatou {u : ℕ → Finset ι} {Y : Ω → ℝ} (hy : Measurable Y)
    (ht : ∀ᵐ w ∂μ, Tendsto (fun n => r.front (u n) w) atTop (𝓝 (Y w))) (t : ℝ) :
    Integrable (fun w => exp (t * Y w)) μ ∧ ∫ w, exp (t * Y w) ∂μ ≤ M t := by
  let f n w := ENNReal.ofReal (exp (t * r.front (u n) w))
  have hb : ∫⁻ w, ENNReal.ofReal (exp (t * Y w)) ∂μ ≤ ENNReal.ofReal (M t) := by
    have hf n : Measurable (f n) :=
      (measurable_const.mul (r.front_meas _)).exp.ennreal_ofReal
    refine le_trans ?_ ((lintegral_liminf_le (u := atTop) (μ := μ) hf).trans ?_)
    · refine le_of_eq (lintegral_congr_ae ?_)
      filter_upwards [ht] with w hw
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hw.const_mul t).rexp).liminf_eq.symm
    · refine le_trans (liminf_le_liminf (.of_forall fun n => ?_)) tendsto_const_nhds.liminf_eq.le
      unfold f
      rw [← ofReal_integral_eq_lintegral_ofReal (r.front_exp _ t).1
        (.of_forall fun _ => exp_nonneg _), (r.front_exp _ t).2]
      exact ENNReal.ofReal_le_ofReal (hM ..)
  have nn : 0 ≤ᵐ[μ] fun w => exp (t * Y w) := .of_forall fun _ => exp_nonneg _
  have hi : Integrable (fun w => exp (t * Y w)) μ := ⟨by fun_prop,
    (hasFiniteIntegral_iff_ofReal nn).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  have hm : 1 ≤ M t := by simpa using hM ∅ t
  rw [← ofReal_integral_eq_lintegral_ofReal hi nn] at hb
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff (zero_le_one.trans hm)).mp hb⟩

lemma split {u : ℕ → Finset ι} {X : Ω → ℝ} (hx : Measurable X)
    (hu : Tendsto u atTop atTop)
    (ht : ∀ᵐ w ∂μ, Tendsto (fun n => r.front (u n) w) atTop (𝓝 (X w))) (s : Finset ι) :
    ∃ G : ℂ → ℂ, (∀ z, AnalyticAt ℂ G z) ∧
      complexMGF X μ = fun z => (∏ i ∈ s, Complex.cosh (z * d i)) * G z := by
  classical
  let Y := X - r.front s
  have hy := hx.sub (r.front_meas s)
  have ht' : ∀ᵐ w ∂μ, Tendsto (fun n => r.front (u n \ s) w) atTop (𝓝 (Y w)) := by
    filter_upwards [ht] with w hw
    refine (hw.sub_const (r.front s w)).congr' ?_
    filter_upwards [hu.eventually (eventually_ge_atTop s)] with n hn
    rw [front, front, front, Finset.sum_sdiff_eq_sub hn, Pi.sub_apply]
  have hi := r.front_indep (s := s)
    (fun n i hi => (Finset.mem_sdiff.mp hi).2) ht'
  refine ⟨complexMGF Y μ, fun z => analyticOnNhd_complexMGF z ?_, ?_⟩
  · have he : integrableExpSet Y μ = Set.univ := Set.eq_univ_of_forall fun t =>
      (r.fatou hM hy ht' t).1
    simp [he]
  · funext z
    have h := mgf_add (r.front_meas s) hy hi z
    rw [show r.front s + Y = X from add_sub_cancel .., r.front_mgf] at h
    exact h

include r in
lemma law [Countable ι] (hd : Summable fun i => d i ^ 2) :
    ∃ X, CoinLaw d M μ X := by
  obtain ⟨X,u,hs,hu,ht⟩ := r.limit hd
  have hx := (Lp.stronglyMeasurable X).measurable
  have hp := Lp.memLp X
  refine ⟨X,hx,hp.integrable (by norm_num),?_,r.fatou hM hx ht,r.split hM hx hu ht⟩
  simp_rw [← Real.norm_eq_abs]
  rw [integral_norm_eq_lintegral_enorm hp.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm hp.aestronglyMeasurable,
    ← hs,Lp.norm_def]
  exact ENNReal.toReal_mono hp.ne (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

end Coin.Family

public theorem exists_coinLaw [Countable ι] {d : ι → ℝ} {M : ℝ → ℝ}
    (hd : Summable fun i => d i ^ 2)
    (hM : ∀ (s : Finset ι) t, ∏ i ∈ s, Real.cosh (t * d i) ≤ M t) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω),
      IsProbabilityMeasure μ ∧ ∃ X, CoinLaw d M μ X := by
  obtain ⟨Ω,m,μ,hμ,⟨r⟩⟩ := Coin.exists_family d
  exact ⟨Ω,m,μ,hμ,r.law hM hd⟩

end Interpolation
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
