module

public import OAI.NumberTheory.BSD.Prob.Law.Defs
import OAI.NumberTheory.HeckeWeil.AR.StrikeExist
public import Mathlib.Analysis.Convex.Function
import OAI.NumberTheory.RankCircuits.Cash

/-! Basic integrable law calculus. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace OAI.NumberTheory.BSD.Law

variable {m n : Law} {a b c s t x : ℝ}

@[simp] lemma mass_zero : (0 : Law).mass = 0 := by simp [mass]

@[simp] lemma mass_dirac (x : ℝ) :
    (dirac x).mass = 1 := by
  simp [mass, μ_dirac]

@[simp] lemma mass_one : (1 : Law).mass = 1 := by
  rw [← dirac_zero, mass_dirac]

@[simp] lemma mass_add (m n : Law) :
    (m+n).mass = m.mass + n.mass :=
  measureReal_add_apply

@[simp] lemma mass_smul (c : ℝ≥0) (m : Law) : (c • m).mass = c * m.mass :=
  measureReal_nnreal_smul_apply _

@[simp] lemma mean_zero : (0 : Law).mean = 0 := by simp [mean]

@[simp] lemma mean_dirac (x : ℝ) :
    (dirac x).mean = x := by
  simp [mean, μ_dirac]

@[simp] lemma mean_one : (1 : Law).mean = 0 := by
  rw [← dirac_zero, mean_dirac]

@[simp] lemma mean_add (m n : Law) :
    (m+n).mean = m.mean + n.mean :=
  integral_add_measure m.int n.int

@[simp] lemma mean_smul (c : ℝ≥0) (m : Law) : (c • m).mean = c * m.mean :=
  integral_smul_nnreal_measure _ _

@[simp] lemma absMean_zero : (0 : Law).absMean = 0 := by simp [absMean]

@[simp] lemma absMean_dirac (x : ℝ) :
    (dirac x).absMean = |x| := by
  simp [absMean, μ_dirac]

@[simp] lemma absMean_one : (1 : Law).absMean = 0 := by
  rw [← dirac_zero, absMean_dirac]; simp

@[simp] lemma absMean_add (m n : Law) :
    (m+n).absMean = m.absMean + n.absMean :=
  integral_add_measure m.int.abs n.int.abs

@[simp] lemma absMean_smul (c : ℝ≥0) (m : Law) : (c • m).absMean = c * m.absMean :=
  integral_smul_nnreal_measure _ _

@[simp] lemma call_zero (s : ℝ) : (0 : Law).call s = 0 := by simp [call]

@[simp] lemma call_dirac (x : ℝ) (s : ℝ) :
    (dirac x).call s = max (x-s) 0 := by
  simp [call, μ_dirac]

@[simp] lemma call_one (s : ℝ) : (1 : Law).call s = max (-s) 0 := by
  rw [← dirac_zero, call_dirac]; simp

@[simp] lemma call_add (m n : Law) (s : ℝ) :
    (m+n).call s = m.call s + n.call s :=
  integral_add_measure (m.call_int s) (n.call_int s)

@[simp] lemma call_smul (c : ℝ≥0) (m : Law) (s : ℝ) : (c • m).call s = c * m.call s :=
  integral_smul_nnreal_measure _ _

@[simp] lemma put_zero (s : ℝ) : (0 : Law).put s = 0 := by simp [put]

@[simp] lemma put_dirac (x : ℝ) (s : ℝ) :
    (dirac x).put s = max (s-x) 0 := by
  simp [put, μ_dirac]

@[simp] lemma put_one (s : ℝ) : (1 : Law).put s = max s 0 := by
  rw [← dirac_zero, put_dirac]; simp

@[simp] lemma put_add (m n : Law) (s : ℝ) :
    (m+n).put s = m.put s + n.put s :=
  integral_add_measure (m.put_int s) (n.put_int s)

@[simp] lemma put_smul (c : ℝ≥0) (m : Law) (s : ℝ) : (c • m).put s = c * m.put s :=
  integral_smul_nnreal_measure _ _

@[simp] lemma tail_zero (s : ℝ) : (0 : Law).tail s = 0 := by simp [tail]

@[simp] lemma tail_dirac (x : ℝ) (s : ℝ) :
    (dirac x).tail s = if s < x then 1 else 0 := by
  simp [tail, μ_dirac, Measure.real, Set.indicator_apply]; split <;> simp

@[simp] lemma tail_one (s : ℝ) : (1 : Law).tail s = if s < 0 then 1 else 0 := by
  rw [← dirac_zero, tail_dirac]

@[simp] lemma tail_add (m n : Law) (s : ℝ) :
    (m+n).tail s = m.tail s + n.tail s :=
  measureReal_add_apply

@[simp] lemma tail_smul (c : ℝ≥0) (m : Law) (s : ℝ) : (c • m).tail s = c * m.tail s :=
  measureReal_nnreal_smul_apply _

@[simp] lemma tail'_zero (s : ℝ) : (0 : Law).tail' s = 0 := by simp [tail']

@[simp] lemma tail'_dirac (x : ℝ) (s : ℝ) :
    (dirac x).tail' s = if s ≤ x then 1 else 0 := by
  simp [tail', μ_dirac, Measure.real, Set.indicator_apply]; split <;> simp

@[simp] lemma tail'_one (s : ℝ) : (1 : Law).tail' s = if s ≤ 0 then 1 else 0 := by
  rw [← dirac_zero, tail'_dirac]

@[simp] lemma tail'_add (m n : Law) (s : ℝ) :
    (m+n).tail' s = m.tail' s + n.tail' s :=
  measureReal_add_apply

@[simp] lemma tail'_smul (c : ℝ≥0) (m : Law) (s : ℝ) : (c • m).tail' s = c * m.tail' s :=
  measureReal_nnreal_smul_apply _

lemma mass_amp (m : Law) (hc : 0 ≤ c) :
    (m.amp c).mass = c * m.mass := by
  rw [amp, mass_smul, Real.coe_toNNReal _ hc]

lemma mass_sum {ι : Type*} (I : Finset ι) (m : ι → Law) :
    (∑ i ∈ I, m i).mass = ∑ i ∈ I, (m i).mass := by
  classical
  induction I using Finset.induction_on <;> simp [*]

lemma mean_amp (m : Law) (hc : 0 ≤ c) :
    (m.amp c).mean = c * m.mean := by
  rw [amp, mean_smul, Real.coe_toNNReal _ hc]

lemma mean_sum {ι : Type*} (I : Finset ι) (m : ι → Law) :
    (∑ i ∈ I, m i).mean = ∑ i ∈ I, (m i).mean := by
  classical
  induction I using Finset.induction_on <;> simp [*]

lemma absMean_amp (m : Law) (hc : 0 ≤ c) :
    (m.amp c).absMean = c * m.absMean := by
  rw [amp, absMean_smul, Real.coe_toNNReal _ hc]

lemma absMean_sum {ι : Type*} (I : Finset ι) (m : ι → Law) :
    (∑ i ∈ I, m i).absMean = ∑ i ∈ I, (m i).absMean := by
  classical
  induction I using Finset.induction_on <;> simp [*]

lemma call_amp (m : Law) (hc : 0 ≤ c) (s : ℝ) :
    (m.amp c).call s = c * m.call s := by
  rw [amp, call_smul, Real.coe_toNNReal _ hc]

lemma call_sum {ι : Type*} (I : Finset ι) (m : ι → Law) (s : ℝ) :
    (∑ i ∈ I, m i).call s = ∑ i ∈ I, (m i).call s := by
  classical
  induction I using Finset.induction_on <;> simp [*]

lemma put_amp (m : Law) (hc : 0 ≤ c) (s : ℝ) :
    (m.amp c).put s = c * m.put s := by
  rw [amp, put_smul, Real.coe_toNNReal _ hc]

lemma put_sum {ι : Type*} (I : Finset ι) (m : ι → Law) (s : ℝ) :
    (∑ i ∈ I, m i).put s = ∑ i ∈ I, (m i).put s := by
  classical
  induction I using Finset.induction_on <;> simp [*]

lemma tail_amp (m : Law) (hc : 0 ≤ c) (s : ℝ) :
    (m.amp c).tail s = c * m.tail s := by
  rw [amp, tail_smul, Real.coe_toNNReal _ hc]

lemma tail_sum {ι : Type*} (I : Finset ι) (m : ι → Law) (s : ℝ) :
    (∑ i ∈ I, m i).tail s = ∑ i ∈ I, (m i).tail s := by
  classical
  induction I using Finset.induction_on <;> simp [*]

lemma tail'_amp (m : Law) (hc : 0 ≤ c) (s : ℝ) :
    (m.amp c).tail' s = c * m.tail' s := by
  rw [amp, tail'_smul, Real.coe_toNNReal _ hc]

lemma tail'_sum {ι : Type*} (I : Finset ι) (m : ι → Law) (s : ℝ) :
    (∑ i ∈ I, m i).tail' s = ∑ i ∈ I, (m i).tail' s := by
  classical
  induction I using Finset.induction_on <;> simp [*]

section
variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
  (f : α → ℝ) (hf : Integrable f μ)

lemma integral_of {φ : ℝ → ℝ} (hφ : Measurable φ) :
    (∫ x, φ x ∂(of μ f hf).μ) = ∫ a, φ (f a) ∂μ :=
  integral_map hf.aemeasurable hφ.aestronglyMeasurable

lemma ae_of_iff {p : ℝ → Prop} (hp : MeasurableSet {x | p x}) :
    (∀ᵐ x ∂(of μ f hf).μ, p x) ↔ ∀ᵐ a ∂μ, p (f a) :=
  ae_map_iff hf.aemeasurable hp

lemma mass_of : (of μ f hf).mass = μ.real univ :=
  map_measureReal_apply_of_aemeasurable hf.aemeasurable MeasurableSet.univ

lemma tail_of (s : ℝ) : (of μ f hf).tail s = μ.real {a | s < f a} :=
  map_measureReal_apply_of_aemeasurable hf.aemeasurable measurableSet_Ioi

lemma tail'_of (s : ℝ) : (of μ f hf).tail' s = μ.real {a | s ≤ f a} :=
  map_measureReal_apply_of_aemeasurable hf.aemeasurable measurableSet_Ici

lemma mean_of : (of μ f hf).mean = ∫ a, f a ∂μ :=
  integral_map hf.aemeasurable (by fun_prop)

lemma absMean_of : (of μ f hf).absMean = ∫ a, |f a| ∂μ :=
  integral_map hf.aemeasurable (by fun_prop)

lemma call_of (s : ℝ) : (of μ f hf).call s = ∫ a, max (f a-s) 0 ∂μ :=
  integral_map hf.aemeasurable (by fun_prop)

lemma put_of (s : ℝ) : (of μ f hf).put s = ∫ a, max (s-f a) 0 ∂μ :=
  integral_map hf.aemeasurable (by fun_prop)

end

@[simp] lemma mass_eq_zero : m.mass = 0 ↔ m = 0 := by
  simp [mass, measureReal_eq_zero_iff, ← μ_inj]

lemma mass_pos : 0 < m.mass ↔ m ≠ 0 :=
  m.mass_nonneg.lt_iff_ne.trans (by rw [ne_comm]; simp)

lemma call_sub_put (m : Law) (s : ℝ) :
    m.call s - m.put s = m.mean - s * m.mass := by
  rw [call, put, ← integral_sub (m.call_int s) (m.put_int s), mean, mass, mul_comm,
    ← smul_eq_mul, ← integral_const, ← integral_sub m.int (integrable_const s)]
  congr 1
  ext x; cash

lemma put_eq (m : Law) (s : ℝ) : m.put s = m.call s - m.mean + s * m.mass := by
  cash [m.call_sub_put s]

lemma absMean_eq (m : Law) : m.absMean = m.call 0 + m.put 0 := by
  rw [absMean, call, put, ← integral_add (m.call_int 0) (m.put_int 0)]
  congr 1
  ext x; cash

@[simp] lemma absMean_nonneg (m : Law) : 0 ≤ m.absMean :=
  integral_nonneg fun _ => abs_nonneg _

lemma abs_mean_le (m : Law) : |m.mean| ≤ m.absMean :=
  abs_integral_le_integral_abs

lemma ext_call (h : ∀ s, m.call s = n.call s) : m = n :=
  μ_injective (HeckeWeil.AR.Strike.ext m.int n.int h)

@[simp] lemma tail_nonneg (m : Law) (s : ℝ) : 0 ≤ m.tail s := measureReal_nonneg
@[simp] lemma tail'_nonneg (m : Law) (s : ℝ) : 0 ≤ m.tail' s := measureReal_nonneg

lemma tail_le_tail' (m : Law) (s : ℝ) : m.tail s ≤ m.tail' s :=
  measureReal_mono Ioi_subset_Ici_self

lemma tail'_le_tail (m : Law) (h : s < t) : m.tail' t ≤ m.tail s :=
  measureReal_mono (Ici_subset_Ioi.mpr h)

lemma tail'_le_mass (m : Law) (s : ℝ) : m.tail' s ≤ m.mass :=
  measureReal_mono (subset_univ _)

lemma tail_le_mass (m : Law) (s : ℝ) : m.tail s ≤ m.mass :=
  measureReal_mono (subset_univ _)

lemma tail_anti (m : Law) : Antitone m.tail :=
  fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)

lemma tail'_anti (m : Law) : Antitone m.tail' :=
  fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)

lemma call_sub_mem (m : Law) (h : s ≤ t) :
    m.call s - m.call t ∈ Icc (m.tail' t * (t-s)) (m.tail s * (t-s)) := by
  rw [call, call, ← integral_sub (m.call_int s) (m.call_int t)]
  exact HeckeWeil.AR.Strike.spread_bounds h

lemma call_anti (m : Law) : Antitone m.call := by
  intro s t h
  cash [(m.call_sub_mem h).1, m.tail'_nonneg t]

lemma put_mono (m : Law) : Monotone m.put := by
  intro s t h
  rw [put_eq, put_eq]
  cash [(m.call_sub_mem h).2, m.tail_le_mass s]

lemma call_add_put_sub (m : Law) (s t : ℝ) :
    m.call s - m.call t + m.put t - m.put s = m.mass * (t-s) := by
  rw [put_eq, put_eq]; ring

lemma call_lip (m : Law) (s t : ℝ) : |m.call s - m.call t| ≤ m.mass * |s-t| := by
  rcases le_total s t with h | h <;>
    cash [m.call_add_put_sub s t, m.call_anti h, m.put_mono h, m.mass_nonneg]

lemma put_lip (m : Law) (s t : ℝ) : |m.put s - m.put t| ≤ m.mass * |s-t| := by
  rcases le_total s t with h | h <;>
    cash [m.call_add_put_sub s t, m.call_anti h, m.put_mono h, m.mass_nonneg]

@[fun_prop] lemma continuous_call (m : Law) : Continuous m.call :=
  HeckeWeil.AR.Strike.continuous m.int

@[fun_prop] lemma continuous_put (m : Law) : Continuous m.put := by
  simp_rw [show m.put = fun s => m.call s - m.mean + s * m.mass from funext m.put_eq]
  fun_prop

lemma call_tendsto (m : Law) : Tendsto m.call atTop (𝓝 0) := by
  rw [show (0 : ℝ) = ∫ _x, (0 : ℝ) ∂m.μ by simp]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => max (x-0) 0) (.of_forall fun s => (m.call_int s).1) _ (m.call_int 0)
  · exact .of_forall fun x =>
      tendsto_const_nhds.congr' ((eventually_ge_atTop x).mono fun s hs => by cash)
  · exact (eventually_ge_atTop 0).mono fun s hs => .of_forall fun x => by cash

lemma put_tendsto (m : Law) : Tendsto m.put atBot (𝓝 0) := by
  rw [show (0 : ℝ) = ∫ _x, (0 : ℝ) ∂m.μ by simp]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => max (0-x) 0) (.of_forall fun s => (m.put_int s).1) _ (m.put_int 0)
  · exact .of_forall fun x =>
      tendsto_const_nhds.congr' ((eventually_le_atBot x).mono fun s hs => by cash)
  · exact (eventually_le_atBot 0).mono fun s hs => .of_forall fun x => by cash

lemma call_eq_zero : m.call s = 0 ↔ m.Upper s :=
  HeckeWeil.AR.Strike.ae_le_iff m.int s

lemma put_eq_zero : m.put s = 0 ↔ m.Lower s := by
  rw [put, integral_eq_zero_iff_of_nonneg (f := fun x => max (s-x) 0) (fun _ => le_max_right ..) (m.put_int _)]
  exact eventually_congr (.of_forall fun x => max_eq_right_iff.trans sub_nonpos)

lemma Upper.mean_le (h : m.Upper s) : m.mean ≤ s * m.mass := by
  cash [m.call_sub_put s, call_eq_zero.mpr h, m.put_nonneg s]

lemma Lower.le_mean (h : m.Lower s) : s * m.mass ≤ m.mean := by
  cash [m.call_sub_put s, put_eq_zero.mpr h, m.call_nonneg s]

lemma Upper.call (h : m.Upper s) (hst : s ≤ t) : m.call t = 0 :=
  le_antisymm ((m.call_anti hst).trans (call_eq_zero.mpr h).le) (m.call_nonneg _)

lemma Lower.put (h : m.Lower t) (hst : s ≤ t) : m.put s = 0 :=
  le_antisymm ((m.put_mono hst).trans (put_eq_zero.mpr h).le) (m.put_nonneg _)

lemma tail_eq_zero : m.tail s = 0 ↔ m.Upper s := by
  simp [tail, measureReal_eq_zero_iff, Upper, ae_iff]; rfl

lemma tail'_eq_mass : m.tail' s = m.mass ↔ m.Lower s := by
  rw [tail', mass, eq_comm, ← sub_eq_zero (a := _), ← measureReal_compl measurableSet_Ici]
  simp [measureReal_eq_zero_iff, Lower, ae_iff]; rfl

/-! ## Operations -/

@[simp] lemma mass_mul (m n : Law) : (m*n).mass = m.mass * n.mass := by
  rw [mass, μ_mul, Measure.conv, map_measureReal_apply (by fun_prop) MeasurableSet.univ,
    preimage_univ, mass, mass]
  simp only [measureReal_def]; rw [← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]

lemma integral_mul {φ : ℝ → ℝ} (h : Integrable φ (m*n).μ) :
    (∫ z, φ z ∂(m*n).μ) = ∫ x, ∫ y, φ (x+y) ∂n.μ ∂m.μ := by
  have h' := (integrable_map_measure h.aestronglyMeasurable
    (measurable_add.aemeasurable)).mp h
  rw [μ_mul, Measure.conv, integral_map measurable_add.aemeasurable h.aestronglyMeasurable]
  exact integral_prod _ h'

lemma integrable_mul_iff {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Integrable φ (m*n).μ ↔ Integrable (fun z => φ (z.1+z.2)) (m.μ.prod n.μ) :=
  integrable_map_measure hφ.aestronglyMeasurable measurable_add.aemeasurable

@[simp] lemma mean_mul (m n : Law) :
    (m*n).mean = m.mean * n.mass + m.mass * n.mean := by
  rw [mean, μ_mul, Measure.conv,
    integral_map measurable_add.aemeasurable (by fun_prop),
    integral_add (m.int.comp_fst _) (n.int.comp_snd _)]
  rw [integral_fun_fst (fun x => x), integral_fun_snd (fun x => x)]
  simp [mean, mass, mul_comm]

lemma call_mul (m n : Law) (s : ℝ) :
    (m*n).call s = ∫ x, n.call (s-x) ∂m.μ := by
  rw [call, integral_mul ((m*n).call_int s)]
  simp_rw [show ∀ x y, x+y-s = y-(s-x) by intros; ring]
  rfl

lemma call_mul_int (m n : Law) (s : ℝ) :
    Integrable (fun x => n.call (s-x)) m.μ := by
  have h := ((integrable_mul_iff (by fun_prop)).mp ((m*n).call_int s)).integral_prod_left
  simpa only [call, show ∀ x y, x+y-s = y-(s-x) by intros; ring] using h

lemma put_mul (m n : Law) (s : ℝ) :
    (m*n).put s = ∫ x, n.put (s-x) ∂m.μ := by
  rw [put, integral_mul ((m*n).put_int s)]
  simp_rw [← sub_sub]
  rfl

lemma put_mul_int (m n : Law) (s : ℝ) :
    Integrable (fun x => n.put (s-x)) m.μ := by
  have h := ((integrable_mul_iff (by fun_prop)).mp ((m*n).put_int s)).integral_prod_left
  simpa only [put, ← sub_sub] using h

@[simp] lemma mass_shift (m : Law) (a : ℝ) : (m.shift a).mass = m.mass := by
  simp [shift]

@[simp] lemma mean_shift (m : Law) (a : ℝ) : (m.shift a).mean = m.mean + m.mass * a := by
  simp [shift]

@[simp] lemma call_shift (m : Law) (a s : ℝ) : (m.shift a).call s = m.call (s-a) := by
  rw [shift, mul_comm, call_mul, μ_dirac, integral_dirac]

@[simp] lemma put_shift (m : Law) (a s : ℝ) : (m.shift a).put s = m.put (s-a) := by
  rw [shift, mul_comm, put_mul, μ_dirac, integral_dirac]

@[simp] lemma tail_shift (m : Law) (a s : ℝ) : (m.shift a).tail s = m.tail (s-a) := by
  rw [tail, μ_shift, map_measureReal_apply (by fun_prop) measurableSet_Ioi, tail]
  congr 1
  ext; simp [sub_lt_iff_lt_add]

@[simp] lemma tail'_shift (m : Law) (a s : ℝ) : (m.shift a).tail' s = m.tail' (s-a) := by
  rw [tail', μ_shift, map_measureReal_apply (by fun_prop) measurableSet_Ici, tail']
  congr 1
  ext; simp

@[simp] lemma mass_scale (m : Law) (a : ℝ) : (m.scale a).mass = m.mass := by
  rw [scale, mass_of, mass]

@[simp] lemma mean_scale (m : Law) (a : ℝ) : (m.scale a).mean = a * m.mean := by
  rw [scale, mean_of, integral_const_mul, mean]

@[simp] lemma absMean_scale (m : Law) (a : ℝ) :
    (m.scale a).absMean = |a| * m.absMean := by
  rw [scale, absMean_of]
  simp_rw [abs_mul, integral_const_mul]; rfl

lemma call_scale_mul (m : Law) (ha : 0 ≤ a) (s : ℝ) :
    (m.scale a).call (a*s) = a * m.call s := by
  rw [scale, call_of, call, ← integral_const_mul]
  congr 1; ext; cash

lemma put_scale_mul (m : Law) (ha : 0 ≤ a) (s : ℝ) :
    (m.scale a).put (a*s) = a * m.put s := by
  rw [scale, put_of, put, ← integral_const_mul]
  congr 1; ext; cash

lemma call_scale (m : Law) (ha : 0 < a) (s : ℝ) :
    (m.scale a).call s = a * m.call (s/a) := by
  rw [← call_scale_mul m ha.le, mul_div_cancel₀ _ ha.ne']

lemma put_scale (m : Law) (ha : 0 < a) (s : ℝ) :
    (m.scale a).put s = a * m.put (s/a) := by
  rw [← put_scale_mul m ha.le, mul_div_cancel₀ _ ha.ne']

lemma tail_scale (m : Law) (ha : 0 < a) (s : ℝ) :
    (m.scale a).tail s = m.tail (s/a) := by
  rw [scale, tail_of, tail]
  congr 1; ext x; simp [div_lt_iff₀ ha, mul_comm]

lemma tail'_scale (m : Law) (ha : 0 < a) (s : ℝ) :
    (m.scale a).tail' s = m.tail' (s/a) := by
  rw [scale, tail'_of, tail']
  congr 1; ext x; simp [div_le_iff₀ ha, mul_comm]

@[simp] lemma mass_rev (m : Law) : m.rev.mass = m.mass := mass_scale ..

@[simp] lemma mean_rev (m : Law) : m.rev.mean = -m.mean := by simp [rev]

@[simp] lemma absMean_rev (m : Law) : m.rev.absMean = m.absMean := by simp [rev]

@[simp] lemma call_rev (m : Law) (s : ℝ) : m.rev.call s = m.put (-s) := by
  rw [rev, scale, call_of, put]
  congr 1; ext; cash

@[simp] lemma put_rev (m : Law) (s : ℝ) : m.rev.put s = m.call (-s) := by
  rw [rev, scale, put_of, call]
  congr 1; ext; cash

lemma tail_rev (m : Law) (s : ℝ) : m.rev.tail s = m.mass - m.tail' (-s) := by
  rw [rev, scale, tail_of, mass, tail', ← measureReal_compl measurableSet_Ici]
  congr 1; ext; simp only [mem_ofPred_eq, mem_compl_iff, mem_Ici]; grind

lemma tail'_rev (m : Law) (s : ℝ) : m.rev.tail' s = m.mass - m.tail (-s) := by
  rw [rev, scale, tail'_of, mass, tail, ← measureReal_compl measurableSet_Ioi]
  congr 1; ext; simp only [mem_ofPred_eq, mem_compl_iff, mem_Ioi]; grind

@[simp] lemma rev_rev (m : Law) : m.rev.rev = m :=
  ext_call fun s => by simp

lemma ext_put (h : ∀ s, m.put s = n.put s) : m = n := by
  have : m.rev = n.rev := ext_call fun s => by simp [h]
  exact by simpa using congrArg rev this

lemma ext_tail' (h : ∀ s, m.tail' s = n.tail' s) : m = n :=
  μ_injective (Measure.ext_of_Ici _ _ fun s =>
    by simpa [tail'] using congrArg ENNReal.ofReal (h s))

lemma mass_normed (hm : m ≠ 0) : m.normed.mass = 1 := by
  rw [normed, mass_amp m (inv_nonneg.mpr m.mass_nonneg), inv_mul_cancel₀]
  exact (mass_pos.mpr hm).ne'

lemma mean_normed (m : Law) : m.normed.mean = m.mean / m.mass := by
  rw [normed, mean_amp m (inv_nonneg.mpr m.mass_nonneg), mul_comm, div_eq_mul_inv]

@[simp] lemma mass_restrict (m : Law) (S : Set ℝ) : (m.restrict S).mass = m.μ.real S :=
  measureReal_restrict_apply_univ S

/-! ## Secant limits -/

lemma secant_left (m : Law) (s : ℝ) :
    Tendsto (fun t => (m.call t - m.call s) / (s-t)) (𝓝[<] s) (𝓝 (m.tail' s)) :=
  HeckeWeil.AR.Strike.slope_left m.int s

lemma secant_right (m : Law) (s : ℝ) :
    Tendsto (fun t => (m.call s - m.call t) / (t-s)) (𝓝[>] s) (𝓝 (m.tail s)) := by
  have h := (m.rev.secant_left (-s)).comp tendsto_neg_nhdsGT
  have h' := (tendsto_const_nhds (x := m.mass)).sub h
  simp only [Function.comp_def, call_rev, neg_neg, tail'_rev, sub_sub_cancel] at h'
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : s < t)
  rw [put_eq, put_eq]
  cash

lemma call_convex (m : Law) : ConvexOn ℝ univ m.call := by
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ a b ha hb hab
  simp only [smul_eq_mul, call]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((m.call_int s).const_mul a) ((m.call_int t).const_mul b)]
  apply integral_mono (m.call_int _) (((m.call_int s).const_mul a).add ((m.call_int t).const_mul b))
  intro x
  change max (x-(a*s+b*t)) 0 ≤ a * max (x-s) 0 + b * max (x-t) 0
  cash

/-! ## Reconstruction from a convex function -/

private lemma anti_of_cvx {C : ℝ → ℝ} (hC : ConvexOn ℝ univ C)
    (hr : Tendsto C atTop (𝓝 0)) : Antitone C := by
  apply antitone_iff_forall_lt.mpr
  intro s t h
  suffices (C t - C s) / (t-s) ≤ 0 by cash
  have hden : Tendsto (fun x : ℝ => x-t) atTop atTop := by
    exact tendsto_atTop.2 fun b => (eventually_ge_atTop (b+t)).mono fun x hx => by cash
  apply ge_of_tendsto ((hr.sub_const (C t)).div_atTop hden)
  filter_upwards [eventually_gt_atTop t] with z hz
  exact hC.slope_mono_adjacent trivial trivial h hz

lemma exists_call {C : ℝ → ℝ} {r d : ℝ} (hC : ConvexOn ℝ univ C)
    (hr : Tendsto C atTop (𝓝 0))
    (hl : Tendsto (fun s => C s - d + s*r) atBot (𝓝 0)) :
    ∃ m : Law, m.call = C ∧ m.mass = r ∧ m.mean = d := by
  let D (s : ℝ) := C (-s) - d + -s*r
  have hD : ConvexOn ℝ univ D := by
    refine ⟨convex_univ, ?_⟩
    intro s _ t _ a b ha hb hab
    have h := hC.2 (mem_univ (-s)) (mem_univ (-t)) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    dsimp [D]
    rw [show -(a*s+b*t) = a*(-s)+b*(-t) by ring]
    cash
  have hl' : Tendsto D atTop (𝓝 0) := hl.comp tendsto_neg_atTop_atBot
  have hca := anti_of_cvx hC hr
  have hda := anti_of_cvx hD hl'
  have hb {s t : ℝ} (h : s ≤ t) : 0 ≤ C s - C t ∧ C s - C t ≤ r*(t-s) := by
    have := hda (neg_le_neg h)
    simp [D] at this
    constructor <;> cash [hca h]
  have hr₀ : 0 ≤ r := by cash [hb zero_le_one]
  have h : HeckeWeil.AR.PricePair C D r d :=
    { rate := hr₀
      call_nonneg := fun s => le_of_tendsto hr ((eventually_ge_atTop s).mono fun _ h => hca h)
      put_nonneg := fun s => le_of_tendsto hl' ((eventually_ge_atTop s).mono fun _ h => hda h)

      anti_call := hca
      anti_put := hda
      parity := fun s => by simp only [D, neg_neg]; ring
      cont := by
        apply LipschitzWith.continuous (K := ⟨r,hr₀⟩)
        apply LipschitzWith.of_dist_le_mul
        intro s t
        change _ ≤ r * _
        rcases le_total s t with h|h <;> cash [hb h]
      convex := hC
      call_tail := hr
      put_tail := hl' }
  exact ⟨⟨_,h.int⟩, funext h.call, h.mass, h.mean⟩

end OAI.NumberTheory.BSD.Law
