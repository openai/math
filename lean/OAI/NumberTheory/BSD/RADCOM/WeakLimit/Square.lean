module
import Mathlib.MeasureTheory.Function.L2Space
public import OAI.NumberTheory.BSD.RADCOM.WeakLimit.Portmanteau

/-!
# Continuous tests with uniformly bounded second moment

Convenient weak convergence upgrade for a fixed real continuous function f:
if the second moments are uniformly bounded, then so is that of the limit,
and the first moments converge.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.WeakLimit

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
variable {ι : Type*}

/-- A continuous function with uniformly bounded second moments. -/
structure SqBound (l : Filter ι) (μ : ι → Measure α) (f : α → ℝ) : Prop where
  cont : Continuous f
  bound : ∃ C, ∀ᶠ i in l,
    Integrable (fun x => f x ^ 2) (μ i) ∧ ∫ x, f x ^ 2 ∂(μ i) ≤ C

variable {l : Filter ι} {μ : ι → Measure α} {ν : Measure α} {f g : α → ℝ}

namespace SqBound

lemma zero (l : Filter ι) (μ : ι → Measure α) : SqBound l μ (fun _ => 0) :=
  ⟨continuous_const, 0, by simp⟩

lemma const (h : WeakLimit l μ ν) (c : ℝ) : SqBound l μ (fun _ => c) := by
  obtain ⟨C,hC⟩ := exists_gt (ν.real univ * c ^ 2)
  refine ⟨continuous_const, C, ?_⟩
  filter_upwards [h.eventually_finite, ((h.real .univ).mul_const _).eventually_le_const hC]
    with i _ hi
  exact ⟨integrable_const _, by simpa [integral_const]⟩

lemma const_mul (hf : SqBound l μ f) (c : ℝ) : SqBound l μ (fun x => c * f x) := by
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨continuous_const.mul hf.cont, c^2 * C, ?_⟩
  filter_upwards [hC] with i hi
  simp only [mul_pow, integral_const_mul]
  exact ⟨hi.1.const_mul _, mul_le_mul_of_nonneg_left hi.2 (sq_nonneg _)⟩

lemma mono_measure (hf : SqBound l μ f) {ρ : ι → Measure α}
    (h : ∀ᶠ i in l, ρ i ≤ μ i) : SqBound l ρ f := by
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨hf.cont, C, ?_⟩
  filter_upwards [hC,h] with i hi le
  exact ⟨hi.1.mono_measure le, (integral_mono_measure le (Eventually.of_forall fun x => sq_nonneg _) hi.1).trans hi.2⟩

lemma smul_measure (hf : SqBound l μ f) (c : ℝ≥0∞) (hc : c ≠ ∞) :
    SqBound l (fun i => c • μ i) f := by
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨hf.cont, c.toReal * C, ?_⟩
  filter_upwards [hC] with i hi
  rw [integral_smul_measure]
  exact ⟨hi.1.smul_measure hc, mul_le_mul_of_nonneg_left hi.2 ENNReal.toReal_nonneg⟩

lemma comp (hf : SqBound l μ f) {β : Type*} [TopologicalSpace β] [MeasurableSpace β]
    {k : β → α} {ρ : ι → Measure β} (hk : Continuous k)
    (h : ∀ᶠ i in l, MeasurePreserving k (ρ i) (μ i)) :
    SqBound l ρ (fun x => f (k x)) := by
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨hf.cont.comp hk, C, ?_⟩
  filter_upwards [hC, h] with i hi hki
  refine ⟨hki.integrable_comp_of_integrable hi.1, ?_⟩
  rw [← hki.map_eq] at hi
  rw [← integral_map hki.measurable.aemeasurable hi.1.aestronglyMeasurable]
  exact hi.2

variable [OpensMeasurableSpace α]

private lemma addAux (hf : SqBound l μ f) (hg : SqBound l μ g)
    {k : α → ℝ} (hk : Continuous k)
    (h : ∀ᶠ i in l, ∀ᵐ x ∂(μ i), k x ^ 2 ≤ f x ^ 2 + g x ^ 2) : SqBound l μ k := by
  obtain ⟨C,hC⟩ := hf.bound
  obtain ⟨D,hD⟩ := hg.bound
  refine ⟨hk, C + D, ?_⟩
  filter_upwards [hC,hD,h] with i hi hj hki
  have ik : Integrable (fun x => k x ^ 2) (μ i) :=
    (hi.1.add hj.1).mono' (hk.pow 2).aestronglyMeasurable
      (hki.mono fun x hx => by simpa)
  refine ⟨ik, (integral_mono_ae ik (hi.1.add hj.1) hki).trans ?_⟩
  rw [integral_add' hi.1 hj.1]
  exact add_le_add hi.2 hj.2

lemma mono (hf : SqBound l μ f) (hg : Continuous g)
    (h : ∀ᶠ i in l, ∀ᵐ x ∂(μ i), |g x| ≤ |f x|) : SqBound l μ g := by
  refine hf.addAux (zero _ _) hg ?_
  filter_upwards [h] with i hi
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero, sq_le_sq]
  exact hi

lemma add (hf : SqBound l μ f) (hg : SqBound l μ g) :
    SqBound l μ (fun x => f x + g x) := by
  refine (hf.const_mul 2).addAux (hg.const_mul 2) (hf.cont.add hg.cont)
    (Eventually.of_forall fun _ => Eventually.of_forall fun x => ?_)
  nlinarith [sq_nonneg (f x - g x), sq_nonneg (f x + g x)]

lemma sub (hf : SqBound l μ f) (hg : SqBound l μ g) :
    SqBound l μ (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add (hg.const_mul (-1))

lemma sum {J : Type*} {s : Finset J} {k : J → α → ℝ} (h : ∀ j ∈ s, SqBound l μ (k j)) :
    SqBound l μ (fun x => ∑ j ∈ s, k j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero l μ
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

lemma mul (hf : SqBound l μ (fun x => f x ^ 2)) (hg : SqBound l μ (fun x => g x ^ 2))
    (cf : Continuous f) (cg : Continuous g) : SqBound l μ (fun x => f x * g x) := by
  refine hf.addAux hg (cf.mul cg) (Eventually.of_forall fun _ => Eventually.of_forall fun x => ?_)
  nlinarith [sq_nonneg (f x ^ 2 - g x ^ 2), sq_nonneg (f x * g x)]

lemma of_sq (hf : SqBound l μ (fun x => f x ^ 2)) (cf : Continuous f)
    (h : WeakLimit l μ ν) : SqBound l μ f := by
  simpa using hf.mul (g := fun _ => 1) (const h _) cf continuous_const

end SqBound
variable [OpensMeasurableSpace α]


lemma integral_le_of_nonneg [l.NeBot] (h : WeakLimit l μ ν)
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) {C : ℝ}
    (hb : ∀ᶠ i in l, Integrable f (μ i) ∧ ∫ x, f x ∂(μ i) ≤ C) :
    Integrable f ν ∧ ∫ x, f x ∂ν ≤ C := by
  let k (n : ℕ) (x : α) := min (f x) (n : ℝ)
  have kn (n x) : 0 ≤ k n x := le_min (hn _) (Nat.cast_nonneg _)
  have kb (n x) : |k n x| ≤ n := by rw [abs_of_nonneg (kn n x)]; exact min_le_right _ _
  have kc (n) : Continuous (k n) := hf.min continuous_const
  have ki (n) (ρ : Measure α) [IsFiniteMeasure ρ] : Integrable (k n) ρ :=
    .of_bound (kc n).aestronglyMeasurable n (Eventually.of_forall (kb n))
  have := h.finite
  have kh (n) : ∫ x, k n x ∂ν ≤ C := by
    refine le_of_tendsto (h.integral (kc n) (kb n)) ?_
    filter_upwards [h.eventually_finite,hb] with i _ hi
    exact (integral_mono (ki n _) hi.1 (fun _ => min_le_left ..)).trans hi.2
  have hC := (integral_nonneg (kn 0)).trans (kh 0)
  have he : ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≤ ENNReal.ofReal C := by
    calc
      _ ≤ ∫⁻ x, ⨆ n, ENNReal.ofReal (k n x) ∂ν := by
        refine lintegral_mono fun x => ?_
        obtain ⟨n,hn⟩ := exists_nat_ge (f x)
        exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (le_min le_rfl hn))
      _ = _ := lintegral_iSup (fun n => (kc n).measurable.ennreal_ofReal) (fun _ _ h x =>
        ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr h)))
      _ ≤ _ := iSup_le fun n =>
        (ofReal_integral_eq_lintegral_ofReal (ki n _) (Eventually.of_forall (kn n))).ge.trans
          (ENNReal.ofReal_le_ofReal (kh n))
  have hi : Integrable f ν :=
    ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn)).mpr
      (he.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn),
    ENNReal.ofReal_le_ofReal_iff hC] at he
  exact ⟨hi,he⟩

lemma SqBound.limit_memLp [l.NeBot] (hf : SqBound l μ f)
    (h : WeakLimit l μ ν) : MemLp f 2 ν := by
  obtain ⟨_,hb⟩ := hf.bound
  exact (memLp_two_iff_integrable_sq hf.cont.aestronglyMeasurable).mpr
    (h.integral_le_of_nonneg (hf.cont.pow 2) (fun _ => sq_nonneg _) hb).1

lemma SqBound.tendsto (hf : SqBound l μ f) (h : WeakLimit l μ ν) :
    Tendsto (fun i => ∫ x, f x ∂(μ i)) l (𝓝 (∫ x, f x ∂ν)) := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  obtain ⟨C,hC⟩ := hf.bound
  have hn := h.integral_le_of_nonneg (hf.cont.pow 2) (fun _ => sq_nonneg _) hC
  have := h.finite
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨a,ha,ha'⟩ : ∃ a : ℝ, 0 < a ∧ a * C < ε / 3 := by
    rcases le_or_gt C 0 with h0 | h0
    · exact ⟨1, one_pos, by linarith⟩
    · obtain ⟨a,ha,ha'⟩ := exists_between (by positivity : (0:ℝ) < ε / 3 / C)
      exact ⟨a,ha,(lt_div_iff₀ h0).mp ha'⟩
  let k (x) := f x / (1 + a * |f x|)
  have hp (x) : 0 < 1 + a * |f x| := by positivity
  have kc : Continuous k := hf.cont.div
    (continuous_const.add (continuous_const.mul hf.cont.abs)) (fun x => (hp x).ne')
  have kb (x) : |k x| ≤ 1 / a := by
    unfold k
    rw [abs_div, abs_of_pos (hp x), div_le_div_iff₀ (hp x) ha]
    nlinarith
  have ke (x) : ‖f x - k x‖ ≤ a * f x ^ 2 := by
    calc
      _ = |f x * (a * |f x|) / (1 + a * |f x|)| := by
        unfold k
        rw [Real.norm_eq_abs, sub_div' (hp x).ne']
        ring_nf
      _ = (a * f x ^ 2) / (1 + a * |f x|) := by
        rw [abs_div, abs_mul, abs_mul, abs_abs, abs_of_pos ha, abs_of_pos (hp x)]
        simp [mul_left_comm, ← sq]
      _ ≤ _ := div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))
  have e (ρ : Measure α) [IsFiniteMeasure ρ]
      (hr : Integrable (fun x => f x ^ 2) ρ ∧ ∫ x, f x ^ 2 ∂ρ ≤ C) :
      dist (∫ x, f x ∂ρ) (∫ x, k x ∂ρ) < ε / 3 := by
    have ik : Integrable k ρ := .of_bound kc.aestronglyMeasurable _ (Eventually.of_forall kb)
    have fi := ((memLp_two_iff_integrable_sq hf.cont.aestronglyMeasurable).mpr hr.1).integrable
      (by norm_num)
    rw [dist_eq_norm, ← integral_sub fi ik]
    refine (norm_integral_le_of_norm_le (hr.1.const_mul a) (Eventually.of_forall ke)).trans_lt ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hr.2 ha.le).trans_lt ha'
  filter_upwards [h.eventually_finite,hC,
    Metric.tendsto_nhds.mp (h.integral kc kb) (ε / 3) (by positivity)] with i _ hi eb
  calc
    _ ≤ _ := dist_triangle4 _ (∫ x, k x ∂(μ i)) (∫ x, k x ∂ν) _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add (e _ hi) eb)
      (by rw [dist_comm]; exact e _ hn)
    _ = ε := by ring

omit [OpensMeasurableSpace α] in
lemma SqBound.exists [PolishSpace α] [BorelSpace α] {u : Ultrafilter ι} {c : ℝ≥0}
    (hf : SqBound u μ f)
    (hm : ∀ᶠ i in u, μ i univ ≤ c)
    (hk : ∀ b : ℝ, ∃ K : Set α, IsCompact K ∧
      ∀ᶠ i in u, ∀ᵐ x ∂(μ i), f x ^ 2 ≤ b → x ∈ K) :
    ∃ ν, WeakLimit u μ ν := by
  obtain ⟨C,hC⟩ := hf.bound
  refine exists_of_tight hm (fun _ hε => ?_)
  obtain ⟨e, _, he, he'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  obtain ⟨b,hb⟩ := exists_gt (max 0 (C / e))
  obtain ⟨hb,hb'⟩ := max_lt_iff.mp hb
  obtain ⟨K,hK,h⟩ := hk b
  refine ⟨_,hK,?_⟩
  filter_upwards [hm,hC,h] with i hi hr hk
  have : IsFiniteMeasure (μ i) := ⟨hi.trans_lt ENNReal.coe_lt_top⟩
  calc
    μ i Kᶜ ≤ μ i {x | b ≤ f x ^ 2} := measure_mono_ae (hk.mono fun _ hx hmem =>
      le_of_not_ge fun hlt => hmem (hx hlt))
    _ ≤ ENNReal.ofReal e := by
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_iff_right₀ hb).mp ?_)
      exact (mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun _ => sq_nonneg _) hr.1 b).trans
          (hr.2.trans ((div_lt_iff₀ (ENNReal.ofReal_pos.mp he)).mp hb').le)
    _ ≤ _ := he'.le

end OAI.NumberTheory.BSD.RADCOM.WeakLimit
