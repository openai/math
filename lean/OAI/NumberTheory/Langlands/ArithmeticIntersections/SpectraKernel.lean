module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pulse
public import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import OAI.Analysis.Langlands.FourierBasic
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# The local prime kernel acting on compact tests

Local finiteness, elementary properties, and convolution, including tests against
the autocorrelation of the pulse. P1 scalar:kernel and modes:kernel.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open Complex Set MeasureTheory Convolution Filter
open scoped ComplexConjugate Topology Pointwise

local notation "PP" => Nat.Primes × ℕ+
local notation "B" => ContinuousLinearMap.mul ℂ ℂ

/-! ### Pole term -/

section

/-- Density of the pole measure. -/
def poleDensity (x : ℝ) : ℝ :=
  Real.exp (x / 2) + Real.exp (-x / 2)

lemma poleDensity_pos (x : ℝ) : 0 < poleDensity x :=
  add_pos (Real.exp_pos _) (Real.exp_pos _)

lemma poleDensity_neg (x : ℝ) : poleDensity (-x) = poleDensity x := by
  rw [poleDensity, poleDensity, neg_neg, add_comm]

@[fun_prop] lemma poleDensity_continuous : Continuous poleDensity := by
  unfold poleDensity
  fun_prop

lemma pole_eq (f : ℝ → ℂ) :
    pole f = ∫ x, (poleDensity x : ℂ) * f x := rfl

variable {f g : ℝ → ℂ}

lemma integrable_pole (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (fun x => (poleDensity x : ℂ) * f x) :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) hfc.mul_left

lemma pole_add (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    pole (fun x => f x + g x) = pole f + pole g := by
  simp only [pole_eq, mul_add]
  exact integral_add (integrable_pole hf hfc) (integrable_pole hg hgc)

lemma pole_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, Continuous (f i))
    (hfc : ∀ i ∈ s, HasCompactSupport (f i)) :
    pole (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, pole (f i) := by
  simp only [pole_eq, Finset.mul_sum]
  exact integral_finsetSum _ fun i hi => integrable_pole (hf i hi) (hfc i hi)

lemma pole_const_mul (c : ℂ) (f : ℝ → ℂ) : pole (fun x => c * f x) = c * pole f := by
  simp only [pole_eq, mul_left_comm _ c, integral_const_mul]

lemma pole_conj (f : ℝ → ℂ) : pole (fun x => conj (f x)) = conj (pole f) := by
  rw [pole_eq, pole_eq, ← integral_conj]
  simp only [map_mul, conj_ofReal]

lemma pole_comp_neg (f : ℝ → ℂ) : pole (fun x => f (-x)) = pole f := by
  rw [pole_eq, ← integral_neg_eq_self]
  simp only [poleDensity_neg, neg_neg, ← pole_eq]

lemma compactLaplace (hf : Continuous f) (hfc : HasCompactSupport f)
    (s : ℂ) : LaplaceIntegrable f s :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) hfc.mul_left

lemma pole_laplace (hf : Continuous f) (hfc : HasCompactSupport f) :
    pole f = laplace f (1 / 2) + laplace f (- (1 / 2)) := by
  rw [pole, laplace, laplace, ← integral_add (compactLaplace hf hfc _).integrable
    (compactLaplace hf hfc _).integrable]
  simp only [ofReal_add, ofReal_exp, ofReal_div, ofReal_neg, ofReal_ofNat, smul_eq_mul,
    neg_div, neg_mul, one_div_mul_eq_div, add_mul]

end

/-! ### Basic kernel properties -/

section

variable (S : Set Nat.Primes) (a : ℝ) (b : PP → ℂ)

/-- The coefficient with omission and weight. -/
def weightedCoeff (m : PP) : ℂ :=
  (Sᶜ.indicator (fun _ => primeWeight m) m.1 : ℝ) * b m

lemma weightedCoeff_conj (m : PP) :
    weightedCoeff S (fun i => conj (b i)) m = conj (weightedCoeff S b m) := by
  rw [weightedCoeff, weightedCoeff, map_mul, conj_ofReal]

lemma timeKernel_eq (f : ℝ → ℂ) :
    timeKernel S a b f = a * pole f - ∑' m,
      (weightedCoeff S b m * f (primeTime m) +
        conj (weightedCoeff S b m) * f (-primeTime m)) := by
  rw [timeKernel]
  refine congrArg (_ - ·) (tsum_congr fun m => ?_)
  by_cases hm : m.1 ∈ S <;> simp [hm, weightedCoeff, mul_add, mul_assoc]

lemma timeKernel_congr {b' : PP → ℂ} (he : ∀ m, m.1 ∉ S → b m = b' m) :
    timeKernel S a b = timeKernel S a b' := by
  funext f
  rw [timeKernel, timeKernel]
  refine congrArg (_ - ·) (tsum_congr fun m => ?_)
  by_cases hm : m.1 ∈ S
  · simp [hm]
  · rw [he m hm]

lemma timeKernel_const_mul (c : ℂ) (f : ℝ → ℂ) :
    timeKernel S a b (fun x => c * f x) = c * timeKernel S a b f := by
  rw [timeKernel_eq, pole_const_mul, timeKernel_eq, mul_sub, ← tsum_mul_left]
  simp only [mul_add, mul_left_comm _ c]

lemma timeKernel_neg (f : ℝ → ℂ) :
    timeKernel S a b (fun x => -f x) = -timeKernel S a b f := by
  simpa using timeKernel_const_mul S a b (-1) f

@[simp] lemma timeKernel_zero : timeKernel S a b (fun _ => 0) = 0 := by
  simpa using timeKernel_const_mul S a b 0 (fun _ => 0)

lemma timeKernel_conj (f : ℝ → ℂ) :
    timeKernel S a b (fun x => conj (f x)) = conj (timeKernel S a (fun i => conj (b i)) f) := by
  rw [timeKernel_eq, pole_conj, timeKernel_eq, map_sub, map_mul, conj_ofReal, conj_tsum]
  simp only [map_add, map_mul, weightedCoeff_conj, conj_conj]

lemma timeKernel_comp_neg (f : ℝ → ℂ) :
    timeKernel S a b (fun x => f (-x)) = timeKernel S a (fun i => conj (b i)) f := by
  rw [timeKernel_eq, timeKernel_eq, pole_comp_neg]
  simp only [weightedCoeff_conj, conj_conj, neg_neg, add_comm]

lemma timeKernel_reflect (f : ℝ → ℂ) :
    timeKernel S a b (fun x => conj (f (-x))) = conj (timeKernel S a b f) := by
  rw [timeKernel_conj S a b (fun x => f (-x)), timeKernel_comp_neg]
  simp only [conj_conj]

lemma weightedCoeff_bound (hb : ∀ m, m.1 ∉ S → ‖b m‖ ≤ 1) (m : PP) :
    ‖weightedCoeff S b m‖ ≤ primeWeight m := by
  by_cases hm : m.1 ∈ S
  · simpa [weightedCoeff, hm] using (primeWeight_pos m).le
  · rw [weightedCoeff, indicator_of_mem (mem_compl hm), norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (primeWeight_pos m).le]
    exact mul_le_of_le_one_right (primeWeight_pos m).le (hb m hm)

lemma exists_primeFinset {K : Set ℝ} (hK : IsCompact K) :
    ∃ s : Finset (PP), ∀ m ∉ s, primeTime m ∉ K ∧ -primeTime m ∉ K := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuousOn_id' _)
  refine ⟨(finite_primeTime_le C).toFinset, fun m hm => ?_⟩
  have h : ¬ primeTime m ≤ C := by simpa using hm
  have hn : ‖primeTime m‖ = primeTime m := Real.norm_of_nonneg (primeTime_pos m).le
  exact ⟨fun he => h (by simpa only [hn] using hC _ he),
    fun he => h (by simpa only [norm_neg, hn] using hC _ he)⟩

variable {f g : ℝ → ℂ}

lemma timeKernel_sum_eq {K : Set ℝ} {s : Finset (PP)}
    (hs : ∀ m ∉ s, primeTime m ∉ K ∧ -primeTime m ∉ K) (hf : Function.support f ⊆ K) :
    timeKernel S a b f = a * pole f - ∑ m ∈ s,
      (weightedCoeff S b m * f (primeTime m) +
        conj (weightedCoeff S b m) * f (-primeTime m)) := by
  rw [timeKernel_eq]
  refine congrArg (_ - ·) (tsum_eq_sum fun m hm => ?_)
  have hz {x} (hx : x ∉ K) : f x = 0 := not_not.mp fun hh => hx (hf hh)
  simp [hz (hs m hm).1, hz (hs m hm).2]

lemma summable_primeKernel (hfc : HasCompactSupport f) :
    Summable fun m =>
      weightedCoeff S b m * f (primeTime m) +
        conj (weightedCoeff S b m) * f (-primeTime m) := by
  obtain ⟨s, hs⟩ := exists_primeFinset hfc
  refine summable_of_ne_finset_zero (s := s) fun m hm => ?_
  simp [image_eq_zero_of_notMem_tsupport (hs m hm).1,
    image_eq_zero_of_notMem_tsupport (hs m hm).2]

lemma timeKernel_add (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    timeKernel S a b (fun x => f x + g x) = timeKernel S a b f + timeKernel S a b g := by
  rw [timeKernel_eq, timeKernel_eq, timeKernel_eq, pole_add hf hfc hg hgc, mul_add,
    sub_add_sub_comm, ← (summable_primeKernel S b hfc).tsum_add (summable_primeKernel S b hgc)]
  refine congrArg (_ - ·) (tsum_congr fun m => ?_)
  rw [mul_add, mul_add, add_add_add_comm]

lemma timeKernel_sub (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    timeKernel S a b (fun x => f x - g x) = timeKernel S a b f - timeKernel S a b g := by
  simp only [sub_eq_add_neg]
  rw [timeKernel_add (g := fun x => -g x) S a b hf hfc hg.neg hgc.neg, timeKernel_neg]

lemma timeKernel_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, Continuous (f i))
    (hfc : ∀ i ∈ s, HasCompactSupport (f i)) :
    timeKernel S a b (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, timeKernel S a b (f i) := by
  simp only [timeKernel_eq, pole_sum s hf hfc, Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact congrArg (_ - ·)
    (Summable.tsum_finsetSum fun i hi => summable_primeKernel S b (hfc i hi))

lemma timeKernel_short (hf : Function.support f ⊆ Ioo (-Real.log 2) (Real.log 2)) :
    timeKernel S a b f = a * pole f := by
  have hs : ∀ m ∉ (∅ : Finset (PP)), primeTime m ∉ Ioo (-Real.log 2) (Real.log 2) ∧
      -primeTime m ∉ Ioo (-Real.log 2) (Real.log 2) :=
    fun m _ => ⟨fun h => (log_two_le_primeTime m).not_gt h.2,
      fun h => (log_two_le_primeTime m).not_gt (neg_lt_neg_iff.mp h.1)⟩
  rw [timeKernel_sum_eq S a b hs hf, Finset.sum_empty, sub_zero]

end

/-! ### Local continuity and integration -/

section

variable (S : Set Nat.Primes) (a : ℝ) (b : PP → ℂ)

lemma timeKernel_bound {K : Set ℝ} (hK : IsCompact K) :
    ∃ C > 0, ∀ {f : ℝ → ℂ} {M : ℝ}, Function.support f ⊆ K →
      (∀ x, ‖f x‖ ≤ M) → ‖timeKernel S a b f‖ ≤ C * M := by
  obtain ⟨s, hs⟩ := exists_primeFinset hK
  let C := ∫ x in K, poleDensity x
  let D := ‖(a : ℂ)‖ * C + ∑ m ∈ s, (‖weightedCoeff S b m‖ + ‖weightedCoeff S b m‖)
  refine ⟨max 1 D, zero_lt_one.trans_le (le_max_left ..), fun {f M} hf hM => ?_⟩
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine le_trans (b := D * M) ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hM₀)
  rw [timeKernel_sum_eq S a b hs hf]
  unfold D
  rw [add_mul]
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hz (x : ℝ) (hx : x ∉ K) : (poleDensity x : ℂ) * f x = 0 :=
      mul_eq_zero_of_right _ (not_not.mp fun hh => hx (hf hh))
    unfold C
    rw [pole_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz, ← integral_mul_const]
    apply norm_integral_le_of_norm_le
    · exact (poleDensity_continuous.continuousOn.integrableOn_compact hK).mul_const _
    · refine Eventually.of_forall fun x => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poleDensity_pos x).le]
      exact mul_le_mul_of_nonneg_left (hM x) (poleDensity_pos x).le
  · rw [Finset.sum_mul]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun m _ => (norm_add_le ..).trans ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))

lemma tendsto_timeKernel {ι : Type*} {l : Filter ι} {K : Set ℝ} {F : ι → ℝ → ℂ} {f : ℝ → ℂ}
    (hK : IsCompact K) (hf : Continuous f) (hfc : Function.support f ⊆ K)
    (hF : ∀ᶠ i in l, Continuous (F i)) (hFc : ∀ᶠ i in l, Function.support (F i) ⊆ K)
    (ht : TendstoUniformly F f l) :
    Tendsto (fun i => timeKernel S a b (F i)) l (𝓝 (timeKernel S a b f)) := by
  obtain ⟨C, hC, h⟩ := timeKernel_bound S a b hK
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hF, hFc, Metric.tendstoUniformly_iff.mp ht (ε / 2 / C) (by positivity)]
    with i hi hic ht
  rw [dist_comm, dist_eq_norm, ← timeKernel_sub S a b hf
    (.of_support_subset_isCompact hK hfc) hi (.of_support_subset_isCompact hK hic)]
  simp only [dist_eq_norm] at ht
  refine lt_of_le_of_lt (h ?_ (fun x => (ht x).le)) ?_
  · exact (Function.support_sub ..).trans (union_subset hfc hic)
  · rw [mul_div_cancel₀ _ hC.ne']
    exact half_lt_self hε

/-- Integrating a family of tests with fixed compact support. -/
lemma timeKernel_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {K : Set ℝ} {F : X → ℝ → ℂ} (hK : IsCompact K) (hFc : ∀ x, Function.support (F x) ⊆ K)
    (hi : Integrable (fun z : X × ℝ => (poleDensity z.2 : ℂ) * F z.1 z.2) (μ.prod volume))
    (hi' : ∀ y, Integrable (fun x => F x y) μ) :
    timeKernel S a b (fun y => ∫ x, F x y ∂μ) = ∫ x, timeKernel S a b (F x) ∂μ := by
  obtain ⟨s, hs⟩ := exists_primeFinset hK
  have h : Function.support (fun y => ∫ x, F x y ∂μ) ⊆ K := by
    intro y hy
    by_contra hyK
    have hz (x) : F x y = 0 := not_not.mp fun hh => hyK (hFc x hh)
    exact hy (by simp [hz])
  have hp : Integrable (fun x => pole (F x)) μ := hi.integral_prod_left
  let Z (m : PP) (f : ℝ → ℂ) := weightedCoeff S b m * f (primeTime m) +
    conj (weightedCoeff S b m) * f (-primeTime m)
  have hz (m : PP) : Integrable (fun x => Z m (F x)) μ :=
    ((hi' _).const_mul _).add ((hi' _).const_mul _)
  have hF (x) : timeKernel S a b (F x) = a * pole (F x) - ∑ m ∈ s, Z m (F x) :=
    timeKernel_sum_eq S a b hs (hFc x)
  simp only [hF]
  rw [timeKernel_sum_eq S a b hs h,
    integral_sub (hp.const_mul _) (integrable_finsetSum s (fun m _ => hz m)),
    integral_const_mul, integral_finsetSum s (fun m _ => hz m)]
  congr 1
  · simp only [pole_eq, ← integral_const_mul (poleDensity _ : ℂ)]
    rw [← integral_integral_swap hi]
  · refine Finset.sum_congr rfl fun m _ => ?_
    unfold Z
    rw [integral_add ((hi' _).const_mul _) ((hi' _).const_mul _),
      integral_const_mul, integral_const_mul]

end

/-! ### Convolution with the prime kernel -/

section

variable (S : Set Nat.Primes) (a : ℝ) (b : PP → ℂ)

/-- Convolution `k * f`. -/
def kConv (f : ℝ → ℂ) (x : ℝ) : ℂ := timeKernel S a b (fun y => f (x - y))

variable {f g : ℝ → ℂ}

lemma compact_sub {s t : Set ℝ} (hs : IsCompact s) (ht : IsCompact t) : IsCompact (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg

lemma kConv_continuous (hf : Continuous f) (hfc : HasCompactSupport f) :
    Continuous (kConv S a b f) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  have hc {z} (hz : z ∈ K) : Function.support (fun y => f (z - y)) ⊆ K - tsupport f := by
    intro y hy
    simpa using sub_mem_sub hz (subset_tsupport f (show z - y ∈ Function.support f from hy))
  refine tendsto_timeKernel S a b (F := fun z y => f (z - y)) (compact_sub hK hfc)
    (by fun_prop) (hc (mem_of_mem_nhds hKx)) (Eventually.of_forall fun _ => by fun_prop)
    (eventually_of_mem hKx fun _ hz => hc hz) ?_
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp (hfc.uniformContinuous_of_continuous hf) ε hε
  exact eventually_of_mem (Metric.ball_mem_nhds x hδ) fun z hz y =>
    h (by rwa [dist_sub_right, dist_comm])

lemma kConv_reflect (f : ℝ → ℂ) (x : ℝ) :
    kConv S a b (fun y => conj (f (-y))) x = conj (kConv S a b f (-x)) := by
  rw [kConv, kConv, ← timeKernel_reflect]
  simp only [sub_eq_add_neg, neg_add]

lemma kConv_convolution_right (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    kConv S a b (f ⋆[B] g) = (f ⋆[B] kConv S a b g) := by
  funext x
  let K := ({x} : Set ℝ) - tsupport f - tsupport g
  have hK : IsCompact K := compact_sub (compact_sub isCompact_singleton hfc) hgc
  let F (z y : ℝ) := f z * g (x - z - y)
  have hL : (fun y => (f ⋆[B] g) (x-y)) = fun y => ∫ z, F z y := by
    funext y
    rw [convolution_def]
    exact integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [sub_right_comm]; rfl)
  have hFc (z) : Function.support (F z) ⊆ K := by
    intro y hy
    obtain ⟨hz, hy⟩ := mul_ne_zero_iff.mp hy
    have hx : x ∈ ({x} : Set ℝ) := rfl
    simpa [K] using sub_mem_sub (sub_mem_sub hx (subset_tsupport f hz)) (subset_tsupport g hy)
  rw [kConv, hL, timeKernel_integral S a b hK hFc, convolution_def]
  · exact integral_congr_ae (Eventually.of_forall fun z =>
      timeKernel_const_mul S a b _ (fun y => g (x - z - y)))
  · apply Continuous.integrable_of_hasCompactSupport (by unfold F; fun_prop)
    apply HasCompactSupport.of_support_subset_isCompact (hfc.prod hK)
    rintro ⟨z,y⟩ h
    have h' : y ∈ Function.support (F z) := right_ne_zero_of_mul h
    exact ⟨subset_tsupport f (left_ne_zero_of_mul h'), hFc _ h'⟩
  · intro y
    exact Continuous.integrable_of_hasCompactSupport (by unfold F; fun_prop) hfc.mul_right

lemma convolutionC_comm (f g : ℝ → ℂ) : (f ⋆[B] g) = g ⋆[B] f := by
  funext x
  rw [convolution_mul_swap, convolution_def]
  exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)

lemma kConv_convolution_left (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    kConv S a b (f ⋆[B] g) = (kConv S a b f ⋆[B] g) := by
  rw [convolutionC_comm, kConv_convolution_right S a b hg hgc hf hfc, convolutionC_comm]

lemma timeKernel_convolution (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    timeKernel S a b (f ⋆[B] (fun x => g (-x))) = ∫ x, f x * kConv S a b g x := by
  let r (x) := f (-x)
  have h := congrFun (kConv_convolution_right S a b (f := r) (by unfold r; fun_prop)
    (hfc.comp_homeomorph (Homeomorph.neg _)) hg hgc) 0
  have he (y : ℝ) : (r ⋆[B] g) (0 - y) = (f ⋆[B] (fun x => g (-x))) y := by
    rw [convolution_def, ← integral_neg_eq_self, convolution_def]
    simp only [r, zero_add, sub_eq_add_neg, neg_neg, neg_add]
  rw [kConv, funext he, convolution_mul_swap] at h
  simpa only [r, zero_sub, neg_neg] using h

lemma pole_conv (hf : Continuous f) (hfc : HasCompactSupport f) (x : ℝ) :
    pole (fun y => f (x - y)) =
      Real.exp (x / 2) * laplace f (- (1 / 2)) + Real.exp (-x / 2) * laplace f (1 / 2) := by
  have h (z : ℂ) : laplace (fun y => f (x - y)) z = exp (z * x) * laplace f (-z) := by
    simpa only [neg_sub, laplace_comp_neg, smul_eq_mul] using
      laplace_comp_sub_right (fun y => f (-y)) x z
  rw [pole_laplace (f := fun y => f (x - y)) (by fun_prop)
    (hfc.comp_homeomorph (Homeomorph.subLeft x)), h, h]
  simp only [neg_mul, one_div_mul_eq_div, neg_neg, neg_div, ofReal_exp, ofReal_neg,
    ofReal_div, ofReal_ofNat]

end

/-! ### Pulse autocorrelation tests -/

section

variable (S : Set Nat.Primes) (a : ℝ) (b : Nat.Primes × ℕ+ → ℂ) (r u : ℝ)

lemma pulseK_eq : pulseK S a b r u = kConv S a b (fun x => (pulseCorr r u x : ℂ)) := rfl

lemma pulseCorr_hasCompactSupportC : HasCompactSupport (fun x => (pulseCorr r u x : ℂ)) :=
  (pulseCorr_hasCompactSupport r u).comp_left (g := ofReal) ofReal_zero

@[fun_prop] lemma pulseK_continuous : Continuous (pulseK S a b r u) :=
  kConv_continuous S a b (by fun_prop) (pulseCorr_hasCompactSupportC ..)

lemma pulseK_neg (x : ℝ) : pulseK S a b r u (-x) = conj (pulseK S a b r u x) := by
  rw [pulseK_eq]
  simpa only [neg_neg, pulseCorr_neg, conj_ofReal] using
    kConv_reflect S a b (fun y => (pulseCorr r u y : ℂ)) (-x)

lemma pulseK_conj (x : ℝ) : pulseK S a (fun i => conj (b i)) r u x =
    conj (pulseK S a b r u x) := by
  simpa only [pulseK, conj_ofReal, conj_conj] using
    timeKernel_conj S a (fun i => conj (b i)) (fun y => (pulseCorr r u (x - y) : ℂ))

lemma pulseK_real (x : ℝ) : ((pulseK S a 1 r u x).re : ℂ) = pulseK S a 1 r u x := by
  have h : conj (pulseK S a 1 r u x) = pulseK S a 1 r u x := by
    rw [← pulseK_conj]
    congr 3
    funext i; simp
  exact conj_eq_iff_re.mp h

lemma timeKernel_pulseCorr {f : ℝ → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    timeKernel S a b (f ⋆[B] (fun x => (pulseCorr r u x : ℂ))) =
      ∫ x, f x * pulseK S a b r u x := by
  simpa only [pulseK_eq, pulseCorr_neg] using timeKernel_convolution S a b hf hfc
    (by fun_prop) (pulseCorr_hasCompactSupportC r u)

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections
