module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Fourier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Cut.Strength
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

open Set Real MeasureTheory
open scoped ContDiff

open Complex (I)
open scoped ComplexConjugate

variable {f g : ℝ → ℂ}

lemma hat_sub (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    hat (fun t => f t - g t) x = hat f x - hat g x := by
  unfold hat
  simp_rw [sub_mul, integral_sub (int_phase hf _) (int_phase hg _)]

lemma Short.sub (hf : Short f) (hg : Short g) : Short (fun t => f t - g t) :=
  ⟨hf.compact.sub hg.compact, hf.mem.sub hg.mem⟩

lemma l2_sub (hf : Short f) (hg : Short g) :
    l2 (fun t => f t - g t) ≤ l2 f + l2 g := by
  apply (l2_triangle hf.mem hg.mem.neg).trans
  rw [l2_congr (f := -g) (.of_forall (fun t => norm_neg (g t)))]

lemma Short.zero : Short (fun _ => 0) :=
  .of_cont continuous_const HasCompactSupport.zero

lemma Short.sum {ι : Type*} (u : Finset ι) {g : ι → ℝ → ℂ}
    (h : ∀ i ∈ u, Short (g i)) : Short (fun x => ∑ i ∈ u, g i x) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using Short.zero
  | @insert i u hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h _ (by simp [hj])))

namespace Cut

def rect (a b : ℝ) (c : ℂ) := (Ioc a b).indicator (fun _ => c)

lemma rect_short (a b : ℝ) (c : ℂ) : Short (rect a b c) := by
  have h := Short.of_cont_indicator (f := fun _ => c) continuous_const
    (show IsCompact (Icc a b) from isCompact_Icc)
  have h' := h.indicator (show MeasurableSet (Ioc a b) from measurableSet_Ioc)
  rwa [indicator_indicator, inter_eq_self_of_subset_left Ioc_subset_Icc_self] at h'

def pulse {k : ℕ} (a b : Fin k → ℝ) (c : Fin k → ℂ) (x : ℝ) :=
  ∑ i, rect (a i) (b i) (c i) x

variable {k : ℕ} {a b : Fin k → ℝ} {c : Fin k → ℂ}

lemma pulse_short : Short (pulse a b c) :=
  Short.sum _ (fun i _ => rect_short (a i) (b i) (c i))

lemma pulse_energy (ha : Apart a b) :
    l2 (pulse a b c) ^ 2 = ∑ i, (b i - a i) * ‖c i‖^2 := by
  have e (x) : ‖pulse a b c x‖^2 = ∑ i, ‖rect (a i) (b i) (c i) x‖^2 := by
    by_cases h : ∃ i, x ∈ Ioc (a i) (b i)
    · obtain ⟨i,hi⟩ := h
      have h0 (j) (hj : j ≠ i) : rect (a j) (b j) (c j) x = 0 :=
        indicator_of_notMem (fun hx => disjoint_left.mp (ha.2 hj) hx hi) _
      unfold pulse
      rw [Fintype.sum_eq_single i h0, Fintype.sum_eq_single i]
      intro j hj
      simp [h0 j hj]
    · push Not at h
      simp [pulse, rect, h]
  rw [l2_sq]
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ => l2_integrable (rect_short _ _ _).mem)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← l2_sq, rect, l2_indicator measurableSet_Ioc, l2_sq, setIntegral_const,
    volume_real_Ioc, max_eq_left (sub_nonneg.mpr (ha.1 i)), smul_eq_mul]

variable {h : ℝ}

lemma pulse_narrow (ha : Apart a b) (hh : 0 ≤ h)
    (hb : ∀ i, b i - a i ≤ h) :
    l2 (pulse a b c) ≤ √h * size 2 c := by
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) size_nn)
  rw [pulse_energy ha, mul_pow, sq_sqrt hh, size_sq, Finset.mul_sum]
  gcongr
  exact hb _

private lemma rect_diff (l r x : ℝ) (z : ℂ) (hh : 0 ≤ h) :
    rect l r z (x+h) - rect l r z x =
    rect l (min (l+h) r) z (x+h) - rect (max (r-h) l) r z x := by
  unfold rect indicator
  simp only [mem_Ioc, le_min_iff, max_lt_iff]
  grind

def diff (h : ℝ) (f : ℝ → ℂ) (x : ℝ) := f (x+h) - f x

lemma pulse_diff (ha : Apart a b) (hh : 0 ≤ h) :
    l2 (diff h (pulse a b c)) ≤ 2 * (√h * size 2 c) := by
  let l := fun i => min (a i + h) (b i)
  let r := fun i => max (b i - h) (a i)
  have hl : Apart a l := by
    have s (i) := Ioc_subset_Ioc (le_refl (a i)) (show l i ≤ b i from min_le_right ..)
    exact ⟨fun i => le_min (by linarith) (ha.1 i),
      fun i j hij => (ha.2 hij).mono (s i) (s j)⟩
  have hr : Apart r b := by
    have s (i) := Ioc_subset_Ioc (show a i ≤ r i from le_max_right ..) (le_refl (b i))
    exact ⟨fun i => max_le (by linarith) (ha.1 i),
      fun i j hij => (ha.2 hij).mono (s i) (s j)⟩
  have he : diff h (pulse a b c) = fun x => pulse a l c (x+h) - pulse r b c x := by
    funext x
    unfold diff pulse
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => rect_diff _ _ _ _ hh)
  rw [he, two_mul]
  apply (l2_sub (pulse_short.add_right h) pulse_short).trans
  rw [l2_add_right]
  apply add_le_add (pulse_narrow hl hh _) (pulse_narrow hr hh _)
  · intro i; unfold l; linarith [min_le_left (a i+h) (b i)]
  · intro i; unfold r; linarith [le_max_left (b i-h) (a i)]

lemma hat_diff (hf : Short f) (hh : 0 < h) {x : ℝ} (hx : h * |x| ≤ 1/2) :
    |x| * ‖hat f x‖ ≤ 2/h * ‖hat (diff h f) x‖ := by
  unfold diff
  rw [hat_sub (hf.add_right h).integrable hf.integrable, hat_add_right, ← sub_one_mul, norm_mul,
      ← mul_assoc]
  gcongr
  let z : ℂ := -I * ↑(-h) * x
  have hz : ‖z‖ = h * |x| := by simp [z,abs_of_pos hh]
  have hz' : ‖z‖ ≤ 1/2 := hz ▸ hx
  have m := Complex.norm_exp_sub_one_sub_id_le (x := z) (by linarith)
  have n := norm_sub_le (Complex.exp z - 1) (Complex.exp z - 1 - z)
  rw [sub_sub_cancel] at n
  change |x| ≤ 2/h * ‖Complex.exp z - 1‖
  rw [div_mul_eq_mul_div, le_div_iff₀ hh, mul_comm _ h, ← hz]
  nlinarith [norm_nonneg z]

private lemma pulse_test (ha : Apart a b) (c : Fin k → ℂ) (hf : Short f) :
    ∑ i, c i * inc (hat f) a b i =
    ∫ x, f x * (-I * x) * hat (pulse a b c) x := by
  let g := fun x => f x * (-I * x)
  have hg : Short g := hf.mul (by fun_prop)
  have hh := hg.hat_contDiff.continuous
  rw [hat_flip hg.integrable pulse_short.integrable]
  unfold pulse
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => ((rect_short _ _ _).mul hh).integrable)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold rect inc
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hf.hasDerivAt_hat t) (hh.intervalIntegrable ..),
      intervalIntegral.integral_of_le (ha.1 i), ← integral_const_mul, ← integral_indicator measurableSet_Ioc]
  simp only [indicator_mul_left]
  rfl

private lemma dual_size (u : Fin k → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ c : Fin k → ℂ, ‖∑ i, c i * u i‖ ≤ C * size 2 c) :
    size 2 u ≤ C := by
  have p := h (fun i => conj (u i))
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum, ← size_sq,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (size 2 u))] at p
  rw [size_congr (u := fun i => conj (u i)) (fun i => Complex.norm_conj _)] at p
  nlinarith

private lemma pulse_bound (ha : Apart a b) (hf : Short f)
    (hg : Short g) {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ x ∈ Function.support f, |x| * ‖hat (pulse a b c) x‖ ≤ C * ‖hat g x‖) :
    ‖∑ i, c i * inc (hat f) a b i‖ ≤ C * (l2 f * (3 * l2 g)) := by
  rw [pulse_test ha c hf]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ x, C * (‖f x‖ * ‖hat g x‖) := by
      refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
        ((hf.mem.norm.integrable_mul hg.hat_mem.norm).const_mul _) (.of_forall fun x => ?_)
      dsimp only
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, one_mul, mul_assoc, mul_left_comm C]
      by_cases hx : f x = 0
      · simp [hx]
      gcongr _ * ?_; exact hs x hx
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((l2_cs hf.mem hg.hat_mem).trans
        (mul_le_mul_of_nonneg_left hg.hat_l2_le l2_nonneg)) hC

variable {Y : ℝ}

lemma pulse_disjoint (ha : Apart a b) (hf : Short f)
    (hY : 0 < Y) (hs : ∀ x ∈ Function.support f, |x| ≤ 2*Y) :
    size 2 (inc (hat f) a b) ≤ 24 * √Y * l2 f := by
  have lf : 0 ≤ l2 f := l2_nonneg
  let δ := 1/(4*Y)
  have hδ : 0 < δ := by unfold δ; positivity
  apply dual_size _ (by positivity)
  intro c
  have hd : Short (diff δ (pulse a b c)) := (pulse_short.add_right δ).sub pulse_short
  have e (x) (hx : x ∈ Function.support f) : δ * |x| ≤ 1/2 := by
    unfold δ; field_simp; linarith [hs x hx]
  apply (pulse_bound ha hf hd (by positivity)
    (fun x hx => hat_diff pulse_short hδ (e x hx))).trans
  calc
    _ ≤ 2/δ * (l2 f * (3 * (2 * (√δ * size 2 c)))) := by
      gcongr; exact pulse_diff ha hδ.le
    _ = _ := by
      unfold δ
      rw [sqrt_div (by norm_num), sqrt_mul (by norm_num)]
      norm_num
      field_simp
      rw [sq_sqrt hY.le]
      have e4 : √4 = 2 := by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]
      rw [e4]; ring

lemma pulse_grid (ha : Grid k a b) (hf : Short f)
    (hY : 0 < Y) (hs : ∀ x ∈ Function.support f, |x| ≤ 2*Y) :
    size 2 (inc (hat f) a b) ≤ 6 * Y / √k * l2 f := by
  have lf : 0 ≤ l2 f := l2_nonneg
  apply dual_size _ (by positivity)
  intro c
  apply (pulse_bound ha.apart hf pulse_short (by positivity)
    (fun x hx => mul_le_mul_of_nonneg_right (hs x hx) (norm_nonneg _))).trans
  calc
    _ ≤ 2 * Y * (l2 f * (3 * (√(1/k) * size 2 c))) := by
      gcongr; exact pulse_narrow ha.apart (by positivity) ha.narrow
    _ = _ := by rw [sqrt_div (by norm_num), sqrt_one]; ring

end Cut
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums
