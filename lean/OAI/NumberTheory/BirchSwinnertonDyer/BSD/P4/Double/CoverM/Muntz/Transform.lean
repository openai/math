module

public import OAI.NumberTheory.BirchSwinnertonDyer.BV
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Decay
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BV
import Mathlib.Analysis.SumOverResidueClass
import Mathlib.MeasureTheory.Integral.IntegralEqImproper


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Double.CoverM

namespace Muntz

open Real Filter Set MeasureTheory
open scoped Topology

def samples (g : ℝ → ℝ) (x h : ℝ) := ∑' m : ℕ, g (x + m * h)

structure CellTest (g : ℝ → ℝ) : Prop where
  supp : ∃ b, ∀ x, g x ≠ 0 → x ∈ Ioc 0 b
  cont : Continuous g
  zero : (∫ x, g x) = 0

variable {g : ℝ → ℝ} {x h C : ℝ}

private lemma cell (hg : Continuous g) (hh : 0 < h) {a : ℝ}
    (herr : ∃ d, ∀ y ∈ Icc a (a + h), |g y - g (a+h/2) - d * (y - (a+h/2))| ≤ C) :
    |(∫ y in a..a+h, g y) - h * g (a+h/2)| ≤ h * C := by
  obtain ⟨d, hd⟩ := herr
  have hi : (∫ y in a..a+h, d * (y - (a+h/2))) = 0 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (continuous_id'.intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := a+h) (C := C) (f := fun y => g y - g (a+h/2) - d * (y - (a+h/2))) (by
      rw [uIoc_of_le (by linarith)]
      exact fun y hy => hd y (Ioc_subset_Icc_self hy))
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub (hg.intervalIntegrable ..)
    intervalIntegrable_const, intervalIntegral.integral_const, hi, smul_eq_mul, sub_zero,
    add_sub_cancel_left, abs_of_pos hh, mul_comm C] at hb
  · exact hb
  all_goals apply Continuous.intervalIntegrable; fun_prop

private lemma samples_bound (hg : CellTest g) (hh : 0 < h) (hx : x ≤ h)
    (v : ℝ → ℝ) (hv : ∀ t, v t ∈ Icc 0 C)
    (herr : ∀ a, ∃ d, ∀ y ∈ Icc a (a+h),
      |g y - g (a+h/2) - d * (y - (a+h/2))| ≤ v (a+h) - v a) :
    |samples g x h| ≤ C := by
  let a (m : ℕ) := x - h - h/2 + m * h
  obtain ⟨b, hb⟩ := hg.supp
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - x + h) / h)
  rw [div_lt_iff₀ hh] at hN
  have hi : ∑ m ∈ Finset.range (N+1), (∫ y in a m..a (m+1), g y) = 0 := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hg.cont.intervalIntegrable ..),
      intervalIntegral.integral_of_le, setIntegral_eq_integral_of_forall_compl_eq_zero, hg.zero]
    · intro y hy
      by_contra he
      obtain ⟨hl, hr⟩ := hb y he
      apply hy
      unfold a
      push_cast
      constructor <;> linarith
    · unfold a
      push_cast
      have : 0 ≤ ((N : ℝ) + 1) * h := by positivity
      linarith
  have hs : ∑ m ∈ Finset.range (N+1), g (a m + h/2) = samples g x h := by
    have h0 : g (a 0 + h / 2) = 0 := by
      by_contra he
      have := (hb _ he).1
      unfold a at this
      push_cast at this
      linarith
    rw [Finset.sum_range_succ', h0, add_zero, samples, tsum_eq_sum (s := Finset.range N)]
    · refine Finset.sum_congr rfl fun m hm => congrArg g ?_
      unfold a
      push_cast
      ring
    intro m hm
    by_contra he
    have hm' : (N : ℝ) ≤ m := by exact_mod_cast (show N ≤ m by simpa using hm)
    have := (hb _ he).2
    linarith [mul_le_mul_of_nonneg_right hm' hh.le]
  apply le_of_mul_le_mul_left _ hh
  calc
    _ = |∑ m ∈ Finset.range (N+1), ((∫ y in a m..a (m+1), g y) -
        h * g (a m + h/2))| := by
      rw [Finset.sum_sub_distrib, hi, ← Finset.mul_sum, hs, zero_sub, abs_neg,
        abs_mul, abs_of_pos hh]
    _ ≤ ∑ m ∈ Finset.range (N+1), h * (v (a (m+1)) - v (a m)) := by
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [show a (m+1) = a m + h by unfold a; push_cast; ring]
      exact cell hg.cont hh (herr _)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun m => v (a m))]
      exact mul_le_mul_of_nonneg_left ((sub_le_self _ (hv _).1).trans (hv _).2) hh.le

private lemma oscill (hg : VariationBound g univ C) :
    ∃ v : ℝ → ℝ, (∀ t, v t ∈ Icc 0 C) ∧ ∀ {a b y z}, y ∈ Icc a b → z ∈ Icc a b →
      |g y - g z| ≤ v b - v a := by
  obtain ⟨v, hm, hv, hb⟩ := hg.exists_control
  refine ⟨v, hv, fun {a b y z} hy hz => ?_⟩
  rw [← Real.dist_eq]
  rcases le_total z y with h | h
  · exact (hb _ trivial _ trivial h).trans (sub_le_sub (hm hy.2) (hm hz.1))
  · rw [dist_comm]
    exact (hb _ trivial _ trivial h).trans (sub_le_sub (hm hz.2) (hm hy.1))

lemma CellTest.sample (hg : CellTest g) (hv : VariationBound g univ C)
    (hh : 0 < h) (hx : x ≤ h) :
    |samples g x h| ≤ C := by
  obtain ⟨v, hv, hb⟩ := oscill hv
  refine samples_bound hg hh hx v hv (fun a => ⟨0, fun y hy => ?_⟩)
  rw [zero_mul, sub_zero]
  exact hb hy ⟨by linarith, by linarith⟩

lemma CellTest.sample' (hg : CellTest g) (hd : Differentiable ℝ g)
    (hv : VariationBound (deriv g) univ C)
    (hh : 0 < h) (hx : x ≤ h) :
    |samples g x h| ≤ C * h := by
  obtain ⟨v, hv, hb⟩ := oscill hv
  refine samples_bound hg hh hx (fun y => v y * h) (fun y =>
    ⟨mul_nonneg (hv y).1 hh.le, mul_le_mul_of_nonneg_right (hv y).2 hh.le⟩) (fun a => ?_)
  let z := a+h/2
  let d := deriv g z
  have hz : z ∈ Icc a (a+h) := by unfold z; constructor <;> linarith
  refine ⟨d, fun y hy => ?_⟩
  rw [← sub_mul, show g y - g z - d * (y - z) = (g y - d * y) - (g z - d * z) by ring,
    ← Real.norm_eq_abs]
  have hv0 := (abs_nonneg _).trans (hb hy hz)
  refine le_trans ((convex_Icc a (a+h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y => g y - d * y) (f' := fun y => deriv g y - d) ?_
    (fun _ ht => hb ht hz) hz hy) (mul_le_mul_of_nonneg_left ?_ hv0)
  · intro t _
    apply HasDerivAt.hasDerivWithinAt
    simpa using! (hd t).hasDerivAt.sub ((hasDerivAt_id' t).const_mul d)
  · rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hy.1, hz.2], by linarith [hy.2, hz.1]⟩

def Supp (R : ℝ) (f : ℝ → ℝ) : Prop := ∀ t, f t ≠ 0 → |t| ≤ R

variable {R a : ℝ} {f : ℝ → ℝ}

lemma Supp.compact (hf : Supp R f) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun {t} h => abs_le.mp (hf t h))

lemma Supp.deriv (hf : Supp R f) : Supp R (deriv f) := by
  intro t ht
  by_contra! h
  have he : f =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact not_ne_iff.mp (fun h' => hy.not_ge (hf _ h'))
  exact ht (by rw [he.deriv_eq]; simp)

/-- Multiplicative test g (when a=1/2). -/
def multTest (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  if 0 < x then exp (a * -log x) * f (-log x) else 0

def ZeroMoment (f : ℝ → ℝ) : Prop := (∫ t, exp (-t/2) * f t) = 0

lemma multTest_supp (hf : Supp R f) {x : ℝ} (hx : multTest a f x ≠ 0) :
    x ∈ Icc (exp (-R)) (exp R) := by
  unfold multTest at hx
  split at hx
  next h =>
    obtain ⟨hl, hr⟩ := abs_le.mp (hf _ (right_ne_zero_of_mul hx))
    exact ⟨(le_log_iff_exp_le h).mp (by linarith), (log_le_iff_le_exp h).mp (by linarith)⟩
  next => contradiction

private def slope (a : ℝ) (f : ℝ → ℝ) (t : ℝ) := (-a) * f t - deriv f t

private lemma slope_supp (hf : Supp R f) : Supp R (slope a f) := by
  intro t ht
  by_cases he : f t = 0
  · exact hf.deriv t (by simpa [slope, he] using ht)
  · exact hf _ he

private lemma multTest_deriv (hf : Supp R f) (hd : Differentiable ℝ f) (a x : ℝ) :
    HasDerivAt (multTest a f) (multTest (a+1) (slope a f) x) x := by
  by_cases hx : 0 < x
  · rw [multTest, _root_.ite_eq_left hx, add_mul, exp_add, one_mul, exp_neg, exp_log hx, slope]
    have ht := (hasDerivAt_log hx.ne').neg
    have h := ((ht.const_mul a).exp.mul ((hd _).hasDerivAt.comp x ht)).congr_of_eventuallyEq
      (f₁ := multTest a f) (by filter_upwards [lt_mem_nhds hx] with y hy; exact _root_.ite_eq_left hy)
    apply h.congr_deriv
    simp only [Function.comp_apply, Pi.neg_apply]
    ring
  rw [multTest, _root_.ite_eq_right hx]
  apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds ((not_lt.mp hx).trans_lt (exp_pos (-R)))] with y hy
  exact not_ne_iff.mp (fun he => hy.not_ge (multTest_supp hf he).1)

lemma multTest_diff (hf : Supp R f) (hd : Differentiable ℝ f) (a : ℝ) :
    Differentiable ℝ (multTest a f) :=
  fun x => (multTest_deriv hf hd a x).differentiableAt

lemma multTest_cell (hf : Supp R f) (hd : Differentiable ℝ f)
    (hm : ZeroMoment f) : CellTest (multTest (1/2) f) where
  supp := ⟨exp R, fun _ h => ⟨(exp_pos _).trans_le (multTest_supp hf h).1,
    (multTest_supp hf h).2⟩⟩
  cont := (multTest_diff hf hd _).continuous
  zero := by
    have him : InjOn (fun t => exp (-t)) univ :=
      fun _ _ _ _ h => neg_inj.mp (exp_eq_exp.mp h)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (fun t => exp (-t)) '' univ),
      integral_image_eq_integral_abs_deriv_smul (f' := fun t => -exp (-t))
        MeasurableSet.univ _ him, setIntegral_univ, ← hm]
    · refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only
      rw [smul_eq_mul, multTest, _root_.ite_eq_left (exp_pos _), abs_neg, abs_of_pos (exp_pos _),
        log_exp, neg_neg, ← mul_assoc, ← exp_add]
      ring_nf
    · intro t _
      apply HasDerivAt.hasDerivWithinAt
      simpa using! ((hasDerivAt_id' t).neg.exp)
    · intro x hx
      exact _root_.ite_eq_right (fun h => hx ⟨-log x, trivial, by simpa using exp_log h⟩)

lemma multTest_var (hf : Supp R f) (hv : VariationBound f univ C) (ha : 0 ≤ a) :
    VariationBound (multTest a f) univ (2 * exp (a * (R+1)) * C) := by
  let t x := -log (max (exp (-(R+1))) x)
  have ht : Antitone t :=
    fun _ _ h => neg_le_neg (log_le_log (lt_max_of_lt_left (exp_pos _)) (max_le_max_left _ h))
  have he : Antitone (fun x => exp (a * t x)) :=
    fun _ _ h => exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht h) ha)
  have hb x : exp (a * t x) ≤ exp (a * (R+1)) := by
    apply exp_le_exp.mpr (mul_le_mul_of_nonneg_left _ ha)
    exact neg_le.mp ((le_log_iff_exp_le (lt_max_of_lt_left (exp_pos _))).mpr (le_max_left ..))
  have hev := (he.antitoneOn univ).variationBound (exp_pos _).le
    (fun _ _ => (exp_pos _).le) (fun x _ => hb x)
  refine ((hev.mul (hv.comp_anti ht) (exp_pos _).le hv.nonneg (fun x _ => ?_)
    (fun _ _ => hv.norm_le_of_compact hf.compact _)).mono (le_of_eq (by ring))).congr ?_
  · simpa using hb x
  intro x _
  rcases le_total (exp (-(R+1))) x with h | h
  · simp only [t, max_eq_right h, multTest, _root_.ite_eq_left ((exp_pos _).trans_le h)]
  have ht' : t x = R+1 := by simp only [t, max_eq_left h, log_exp, neg_neg]
  have hf' : f (t x) = 0 := by
    by_contra hh
    linarith [(abs_le.mp (hf _ hh)).2]
  have hx := h.trans_lt (exp_lt_exp.mpr (show -(R+1) < -R by linarith))
  have h0 : multTest a f x = 0 :=
    not_ne_iff.mp (fun he => hx.not_ge (multTest_supp hf he).1)
  simp [hf', h0]

lemma multTest_deriv_var (hf : Supp R f) (hd : Differentiable ℝ f)
    (hv : VariationBound f univ C) (hv' : VariationBound (deriv f) univ C) :
    VariationBound (deriv (multTest (1/2) f)) univ (3 * exp (3/2 * (R+1)) * C) := by
  rw [show deriv (multTest (1/2) f) = multTest (3/2) (slope (1/2) f) by
    funext x
    rw [(multTest_deriv hf hd _ _).deriv, show (1:ℝ)/2+1 = 3/2 by norm_num]]
  have hv'' := (hv.const_mul (-(1/2))).sub hv'
  apply (multTest_var (slope_supp hf) hv'' (by norm_num)).mono
  norm_num
  exact le_of_eq (by ring)

end Muntz
end BSD.P4.Double.CoverM


namespace BSD.P4.Double.CoverM

namespace Muntz

open Real Filter Set MeasureTheory P1
open scoped Topology _root_.ContDiff

def weight (M n : ℕ) := if n ≠ 0 ∧ n.Coprime M then exp (-log n/2) else 0

/-- Müntz summation, omitting primes dividing M. -/
def Z (M : ℕ) (f : ℝ → ℝ) (t : ℝ) :=
  ∑' n : ℕ, weight M n * f (t - log n)

variable (M : ℕ) {R t C : ℝ} {f : ℝ → ℝ}

lemma term_range (hf : Supp R f) {n : ℕ}
    (hn : weight M n * f (t - log n) ≠ 0) :
    (n ≠ 0 ∧ n.Coprime M) ∧ -R ≤ t ∧ (n : ℝ) ≤ exp (t+R) := by
  have he : n ≠ 0 ∧ n.Coprime M := by
    by_contra h
    exact hn (by rw [weight, _root_.ite_eq_right h, zero_mul])
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he.1
  have := (abs_le.mp (hf _ (right_ne_zero_of_mul hn))).1
  exact ⟨he, by linarith [log_nonneg h1], (log_le_iff_le_exp (by linarith)).mp (by linarith)⟩

private lemma hasSum_short (hf : Supp R f) {N : ℕ} (hN : exp (t+R) < N) :
    HasSum (fun n : ℕ => weight M n * f (t - log n))
      (∑ n ∈ Finset.range N, weight M n * f (t - log n)) := by
  refine hasSum_sum_of_ne_finset_zero (fun n hn => ?_)
  by_contra he
  have h := (term_range M hf he).2.2.trans_lt hN
  exact hn (Finset.mem_range.mpr (by exact_mod_cast h))

lemma hasSum_Z (hf : Supp R f) (t : ℝ) :
    HasSum (fun n : ℕ => weight M n * f (t - log n)) (Z M f t) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp (t+R))
  exact (hasSum_short M hf hN).summable.hasSum

lemma Z_eq_sum (hf : Supp R f) {N : ℕ} (hN : exp (t+R) < N) :
    Z M f t = ∑ n ∈ Finset.range N, weight M n * f (t - log n) :=
  (hasSum_short M hf hN).tsum_eq

private lemma Z_local (hf : Supp R f) {N : ℕ} (hN : exp (t+R) < N) :
    Z M f =ᶠ[𝓝 t] fun x => ∑ n ∈ Finset.range N, weight M n * f (x - log n) :=
  (((continuous_id.add continuous_const).rexp.continuousAt).eventually (gt_mem_nhds hN)).mono
    (fun _ hx => Z_eq_sum M hf hx)

lemma Z_support (hf : Supp R f) (hz : Z M f t ≠ 0) : -R ≤ t := by
  by_contra ht
  have he (n : ℕ) : weight M n * f (t - log n) = 0 := by
    by_contra h
    exact ht (term_range M hf h).2.1
  exact hz (by simp [Z, he])

lemma smooth_Z (hf : Supp R f) (hs : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Z M f) := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (exp (t+R))
  refine ContDiffAt.congr_of_eventuallyEq (ContDiff.contDiffAt ?_) (Z_local M hf hN)
  fun_prop

lemma deriv_Z (hf : Supp R f) (hd : Differentiable ℝ f) :
    deriv (Z M f) = Z M (deriv f) := by
  funext t
  obtain ⟨N, hN⟩ := exists_nat_gt (exp (t+R))
  rw [Z_eq_sum M hf.deriv hN]
  refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq ?_ (Z_local M hf hN))
  apply HasDerivAt.fun_sum
  intro n _
  apply HasDerivAt.const_mul
  simpa using! (hd _).hasDerivAt.comp t ((hasDerivAt_id' t).sub_const (log n))

private lemma term_eq (f : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    weight M n * f (t - log n) =
      (if n.Coprime M then exp (-t/2) else 0) * multTest (1/2) f (n * exp (-t)) := by
  by_cases hn : n = 0
  · simp [hn, weight, multTest]
  have hn' : 0 < (n : ℝ) := by positivity
  by_cases h : n.Coprime M
  · rw [weight, _root_.ite_eq_left ⟨hn, h⟩, _root_.ite_eq_left h, multTest, _root_.ite_eq_left (by positivity),
      log_mul hn'.ne' (exp_ne_zero _), log_exp, ← mul_assoc, ← exp_add]
    ring_nf
  · simp [weight, h]

private lemma Z_bound [NeZero M] (hf : Supp R f) {a : ℝ}
    (ha : 0 ≤ a) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hb : ∀ x, x ≤ M * exp (-t) →
      |samples (multTest (1/2) f) x (M * exp (-t))| ≤ C * exp ((1/2-a) * t)) :
    exp (a * |t|) * |Z M f t| ≤ M * exp (a * (2*R)) * C := by
  by_cases hz : Z M f t = 0
  · rw [hz, abs_zero, mul_zero]
    positivity
  have ht := Z_support M hf hz
  have he : exp (a * |t| + (-t/2) + (1/2-a) * t) ≤ exp (a * (2*R)) := by
    have : |t| - t ≤ 2*R := by cases abs_cases t <;> linarith
    exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left this ha])
  rw [Z, Nat.sumByResidueClasses (hasSum_Z M hf t).summable M]
  simp_rw [term_eq, Nat.coprime_add_mul_left_left, Nat.cast_add, Nat.cast_mul, tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (exp_pos _).le).trans ?_
  rw [Finset.mul_sum]
  refine le_trans (b := ∑ _j : ZMod M, exp (a * (2*R)) * C) (Finset.sum_le_sum fun j _ => ?_)
    (by simp [ZMod.card, mul_assoc])
  rw [abs_mul]
  have hi : |if j.val.Coprime M then exp (-t/2) else 0| ≤ exp (-t/2) := by
    split <;> simp [(exp_pos _).le]
  simp_rw [show ∀ m : ℕ, (j.val + M * (m : ℝ)) * exp (-t) =
    j.val * exp (-t) + m * (M * exp (-t)) from fun _ => by ring]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hi
    (hb _ (mul_le_mul_of_nonneg_right (by exact_mod_cast (ZMod.val_lt j).le) (exp_pos _).le))
    (abs_nonneg _) (exp_pos _).le) (exp_pos _).le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he hC)
  rw [exp_add, exp_add]
  ring

/-- Variation estimate for Z. -/
lemma Z_half [NeZero M] (hR : 0 ≤ R) (hf : Supp R f) (hd : Differentiable ℝ f)
    (hm : ZeroMoment f) (hv : VariationBound f univ C) (t : ℝ) :
    exp (1/2 * |t|) * |Z M f t| ≤
      M * exp (1/2 * (2*R)) * (2 * exp (1/2 * (R+1)) * C) := by
  have := hv.nonneg
  refine Z_bound M hf (by norm_num) hR (by positivity) fun x hx => ?_
  rw [sub_self, zero_mul, exp_zero, mul_one]
  have hM : 0 < M := NeZero.pos M
  exact (multTest_cell hf hd hm).sample (multTest_var hf hv (by norm_num)) (by positivity) hx

lemma ZeroMoment.deriv (hm : ZeroMoment f) (hf : Supp R f) (hd : ContDiff ℝ ∞ f) :
    ZeroMoment (deriv f) := by
  let u t := exp (-t/2)
  have hu t : HasDerivAt u ((-1/2) * u t) t := by
    apply (((hasDerivAt_id' t).neg.div_const 2).exp).congr_deriv
    simp only [Pi.neg_apply, u]
    ring
  have hcont : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  change (∫ t, u t * _root_.deriv f t) = 0
  rw [integral_mul_deriv_eq_deriv_mul_of_integrable (u' := fun t => (-1/2) * u t)
    (fun t _ => hu t) (fun t _ => (hd.differentiable (by simp) t).hasDerivAt)]
  · simp_rw [mul_assoc, integral_const_mul]
    rw [show (∫ t, u t * f t) = 0 from hm, mul_zero, neg_zero]
  · exact (hcont.mul (hd.continuous_deriv (by simp))).integrable_of_hasCompactSupport
      (hf.deriv.compact.mul_left)
  · exact ((continuous_const.mul hcont).mul hd.continuous).integrable_of_hasCompactSupport hf.compact.mul_left
  · exact (hcont.mul hd.continuous).integrable_of_hasCompactSupport hf.compact.mul_left

def ZCost (M : ℕ) (R : ℝ) :=
  M * exp (3/2 * (2*R)) * (3 * exp (3/2 * (R+1)) * 2 * M)

lemma ZCost_nonneg (R : ℝ) : 0 ≤ ZCost M R := by unfold ZCost; positivity

variable [NeZero M] {J : Type*}

private lemma Z_iterated (hR : 0 ≤ R) {f : J → ℝ → ℝ} (hd : HasDecay 1 f)
    (j : J) (hf : Supp R (f j)) (hm : ZeroMoment (f j)) (k : ℕ) (t : ℝ) :
    exp (3/2 * |t|) * |iteratedDeriv k (Z M (f j)) t| ≤ ZCost M R * decayNorm 1 (k+2) f := by
  induction k generalizing f with
  | zero =>
    rw [iteratedDeriv_zero]
    have hd' := (hd.smooth j).differentiable (by simp)
    let D := 2/1 * decayNorm 1 2 f
    have hv : VariationBound (f j) univ D :=
      (hd.variationBound zero_lt_one j).mono
        (mul_le_mul_of_nonneg_left (hd.monotone_norm (by decide)) (by norm_num))
    have hv' : VariationBound (deriv (f j)) univ D :=
      (hd.deriv.variationBound zero_lt_one j).mono
        (mul_le_mul_of_nonneg_left (hd.norm_deriv 1) (by norm_num))
    have := hv.nonneg
    have hM : 0 < M := NeZero.pos M
    refine (Z_bound M hf (by norm_num) hR (C := 3 * exp (3/2 * (R+1)) * D * M)
        (by positivity) (fun x hx => ?_)).trans (le_of_eq ?_)
    · refine ((multTest_cell hf hd' hm).sample' (multTest_diff hf hd' _)
        (multTest_deriv_var hf hd' hv hv') (by positivity) hx).trans ?_
      exact le_of_eq (by ring_nf)
    · unfold D ZCost
      ring
  | succ k ih =>
    rw [iteratedDeriv_succ', deriv_Z M hf ((hd.smooth j).differentiable (by simp))]
    exact (ih hd.deriv hf.deriv (hm.deriv hf (hd.smooth j))).trans
      (mul_le_mul_of_nonneg_left (hd.norm_deriv (k+2)) (ZCost_nonneg ..))

/-- Taylor estimate for all derivatives. -/
lemma Z_decay (hR : 0 ≤ R) {f : J → ℝ → ℝ} (hd : HasDecay 1 f)
    (hf : ∀ j, Supp R (f j)) (hm : ∀ j, ZeroMoment (f j)) :
    HasDecay (3/2) (fun j => Z M (f j)) ∧
      ∀ k, decayNorm (3/2) k (fun j => Z M (f j)) ≤ ZCost M R * decayNorm 1 (k+2) f :=
  hasDecay_and_norm_le _ (fun _ => mul_nonneg (ZCost_nonneg ..) (decayNorm_nonneg ..))
    (fun j => smooth_Z M (hf j) (hd.smooth j))
    (fun _ _ hl j t => (Z_iterated M hR hd j (hf j) (hm j) _ t).trans
      (mul_le_mul_of_nonneg_left (hd.monotone_norm (by omega)) (ZCost_nonneg ..)))

end Muntz
end BSD.P4.Double.CoverM

end OAI.NumberTheory.BirchSwinnertonDyer
