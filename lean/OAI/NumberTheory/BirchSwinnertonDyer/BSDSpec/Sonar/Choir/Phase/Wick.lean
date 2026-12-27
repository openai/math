module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Phase
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Complex.Liouville

/-!
# Packing pairings

Singletons, pairs, and the error from triples and collisions, via
exponential generating functions (MGF). Then Cauchy extracts moments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir

open Set MeasureTheory Filter
open scoped Topology

open ProbabilityTheory
open scoped NNReal

namespace Phase

variable {δ : ℝ}

private structure Wick (δ w : ℝ) (X x : ℂ) : Prop where
  small : ‖x‖ ≤ w
  bound : ‖X‖ ≤ Real.exp (2*w)
  error : ‖X - Complex.exp x‖ ≤ 2*δ*w * Real.exp (2*w)

private theorem Wick.mul {u v : ℝ} {X Y x y : ℂ} (h : Wick δ u X x) (g : Wick δ v Y y) :
    Wick δ (u+v) (X*Y) (x+y) where
  small := (norm_add_le ..).trans (add_le_add h.small g.small)
  bound := by
    rw [norm_mul, mul_add, Real.exp_add]
    exact mul_le_mul h.bound g.bound (norm_nonneg _) (by positivity)
  error := by
    have p : ‖Complex.exp x‖ ≤ Real.exp (2*u) :=
      (Complex.norm_exp_le_exp_norm _).trans
        (Real.exp_le_exp.mpr (by linarith [h.small, norm_nonneg x]))
    rw [Complex.exp_add]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp x * Y) _).trans ?_
    rw [← sub_mul, ← mul_sub, norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul h.error g.bound (norm_nonneg _)
      ((norm_nonneg _).trans h.error)) (mul_le_mul p g.error (norm_nonneg _) (by positivity))).trans ?_
    rw [mul_add 2, Real.exp_add]
    exact le_of_eq (by ring)

private theorem wick_prod {ι : Type*} {w : ι → ℝ} {X x : ι → ℂ}
    (h : ∀ i, Wick δ (w i) (X i) (x i)) (s : Finset ι) :
    Wick δ (∑ i ∈ s, w i) (∏ i ∈ s, X i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    constructor <;> simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).mul ih

/-- Allow multiple pairs at the same prime: exponential of the pair. -/
private theorem fill {w : ℝ} {X x : ℂ} (hd : δ ≤ 1) (hw : w ≤ δ) (hx : ‖x‖ ≤ w)
    (h : ‖X - (1+x)‖ ≤ δ*w) : Wick δ w X x := by
  have p := (norm_nonneg _).trans hx
  have := p.trans hw
  refine ⟨hx, ?_, ?_⟩
  · refine (norm_le_norm_sub_add X (1+x)).trans ?_
    refine (add_le_add (h.trans (mul_le_of_le_one_left p hd)) (norm_add_le ..)).trans ?_
    rw [norm_one]
    linarith [Real.add_one_le_exp (2*w)]
  · refine (norm_sub_le_norm_sub_add_norm_sub X (1+x) _).trans ?_
    rw [norm_sub_rev (1+x), ← sub_sub (Complex.exp x)]
    have e := Complex.norm_exp_sub_one_sub_id_le (hx.trans (hw.trans hd))
    rw [sq] at e
    refine (add_le_add h (e.trans (mul_le_mul (hx.trans hw) hx (norm_nonneg _) this))).trans ?_
    rw [← two_mul, ← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))

private lemma triple (t : ℂ) (ht : ‖t‖ ≤ δ) (hd : δ ≤ 1) :
    ‖Complex.exp t - (1 + t + t^2/2)‖ ≤ δ*‖t‖^2 := by
  have h := Complex.exp_bound (ht.trans hd) (by decide : 0 < 3)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  refine h.trans ?_
  rw [pow_succ' ‖t‖]
  exact (mul_le_of_le_one_right (by positivity) (by norm_num)).trans
    (mul_le_mul_of_nonneg_right ht (by positivity))

/-- Second-order term for variance v. -/
private def matchPair (z : ℂ) (v : ℝ) := z^2 * v / 2

private lemma pair_bound (z : ℂ) (v : ℝ) :
    ‖matchPair z v‖ ≤ ‖z‖^2 * |v| := by
  rw [matchPair, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_ofNat]
  exact half_le_self (by positivity)

private lemma solo_small {f : Circle → ℝ} {v : ℝ} {z : ℂ}
    (hf : Continuous f) (hv : ∫ u, f u ^ 2 ∂wheel = v)
    (hs : ∀ u, ‖z‖ * |f u| ≤ δ) :
    ‖z‖^2 * v ≤ δ^2 := by
  rw [← hv, ← integral_const_mul]
  refine (integral_mono (int_cpt (by fun_prop)) (integrable_const (δ^2)) (fun u => ?_)).trans ?_
  · simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (by positivity) (hs u) 2
  · simp

/-- One prime: singleton zero, triple-or-higher remainder bounded
using pointwise smallness and two factors in L². -/
private theorem one_prime {f : Circle → ℝ} {v : ℝ} {z : ℂ}
    (hf : Continuous f) (hm : ∫ u, f u ∂wheel = 0) (hv : ∫ u, f u ^ 2 ∂wheel = v)
    (hd : δ ∈ Icc 0 1) (hs : ∀ u, ‖z‖ * |f u| ≤ δ) :
    Wick δ (‖z‖^2 * v) (complexMGF f wheel z) (matchPair z v) := by
  have p : 0 ≤ v := hv ▸ integral_nonneg (fun _ => sq_nonneg _)
  refine fill hd.2 ((solo_small hf hv hs).trans ?_)
    (by simpa only [abs_of_nonneg p] using pair_bound z v) ?_
  · rw [sq]
    exact mul_le_of_le_one_right hd.1 hd.2
  have e : ∫ u, 1 + z*f u + z^2*((f u ^ 2 : ℝ):ℂ)/2 ∂wheel =
      1 + matchPair z v := by
    rw [integral_add, integral_add, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_complex_ofReal, hm, Complex.ofReal_zero, mul_zero, add_zero,
      integral_div, integral_const_mul, integral_complex_ofReal, hv]
    · rfl
    all_goals exact int_cpt (by fun_prop)
  rw [← e, complexMGF, ← integral_sub, ← hv, ← integral_const_mul, ← integral_const_mul]
  · refine norm_integral_le_of_norm_le (int_cpt (by fun_prop)) (.of_forall (fun u => ?_))
    have h := triple (z * f u) (by simpa using hs u) hd.2
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      Complex.ofReal_pow] using h
  all_goals exact int_cpt (by fun_prop)

private theorem Wick.finish {w : ℝ} {X x y : ℂ} (h : Wick δ w X x)
    (hw : w ≤ 1) (hd : δ ∈ Icc 0 1) (hy : ‖y - x‖ ≤ δ) :
    ‖X - Complex.exp y‖ ≤ 4 * Real.exp 2 * δ := by
  have p := (norm_nonneg _).trans h.small
  have := hd.1
  have h₁ : ‖X - Complex.exp x‖ ≤ 2*δ*1 * Real.exp 2 := by
    refine h.error.trans ?_
    gcongr
    linarith
  have h₂ : ‖Complex.exp x - Complex.exp y‖ ≤ Real.exp 2 * (2*δ) := by
    have hx := (Complex.norm_exp_le_exp_norm x).trans
      (Real.exp_le_exp.mpr (h.small.trans (hw.trans (show (1:ℝ) ≤ 2 by norm_num))))
    rw [norm_sub_rev, show Complex.exp y = Complex.exp x * Complex.exp (y-x) by
      rw [← Complex.exp_add, add_sub_cancel], ← mul_sub_one, norm_mul]
    refine mul_le_mul hx ?_ (norm_nonneg _) (by positivity)
    exact (Complex.norm_exp_sub_one_le (hy.trans hd.2)).trans (by gcongr)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ h₂).trans (le_of_eq (by ring)))

variable {q : Pitch} {a : q.Key → ℂ}

def variance (a : q.Key → ℂ) := ∑ k, ‖a k‖^2 / 2

private lemma chorus_mgf (z : ℂ) :
    complexMGF (chorus a) (fair q) z = ∏ v, complexMGF (solo a v) wheel z := by
  simp only [complexMGF, chorus, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  exact integral_fintype_prod_eq_prod (fun v u => Complex.exp (z * solo a v u))

private theorem chorus_wick {z : ℂ} (hd : δ ∈ Icc 0 1)
    (hs : ∀ v u, ‖z‖ * |solo a v u| ≤ δ) :
    Wick δ (‖z‖^2 * variance a) (complexMGF (chorus a) (fair q) z)
      (matchPair z (variance a)) := by
  rw [chorus_mgf, variance, Fintype.sum_prod_type, Finset.mul_sum, matchPair, Complex.ofReal_sum,
    Finset.mul_sum, Finset.sum_div]
  exact wick_prod (fun v => one_prime (solo_continuous a v)
    (solo_mean a v) (solo_var a v) hd (hs v)) Finset.univ

/-- Coefficient estimates sufficing for a δ-scale moment comparison. -/
structure Score (B δ : ℝ) (a : q.Key → ℂ) (V : ℝ) : Prop where
  support : ∀ k, a k ≠ 0 → q.freq k ≤ q.cap
  small (v : q.Pool) : ∑ j, ‖a (v,j)‖ ≤ B * δ
  diagonal : |variance a - V| ≤ B * δ
  bound : variance a ≤ B

variable {V : ℝ≥0} {B : ℝ}

private theorem mgf (hB : 1 ≤ B) (hd : δ ∈ Icc 0 1) (h : Score B δ a V)
    (z : ℂ) (hz : ‖z‖ = B⁻¹) :
    ‖complexMGF (chorus a) (fair q) z - complexMGF id (gaussianReal 0 V) z‖ ≤
      4 * Real.exp 2 * δ := by
  have p := lt_of_lt_of_le zero_lt_one hB
  have small (v u) : ‖z‖ * |solo a v u| ≤ δ := by
    rw [hz, inv_mul_le_iff₀ p]
    exact (solo_bound ..).trans (h.small v)
  have Z : ‖z‖^2 * B ≤ 1 := by
    rw [hz, sq, mul_assoc, inv_mul_cancel₀ p.ne', mul_one]
    exact inv_le_one_of_one_le₀ hB
  rw [complexMGF_id_gaussianReal, Complex.ofReal_zero, mul_zero, zero_add, mul_comm _ (z^2)]
  apply (chorus_wick hd small).finish ((mul_le_mul_of_nonneg_left h.bound (sq_nonneg _)).trans Z) hd
  rw [matchPair, ← sub_div, ← mul_sub, ← Complex.ofReal_sub]
  refine (pair_bound ..).trans ?_
  rw [abs_sub_comm]
  refine (mul_le_mul_of_nonneg_left h.diagonal (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hd.1 Z

section
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {X : α → ℝ} {Y : β → ℝ}

private lemma entire (h : integrableExpSet X μ = univ) :
    Differentiable ℂ (complexMGF X μ) :=
  fun _ => (hasDerivAt_complexMGF (by simp [h])).differentiableAt

private lemma extract (h : integrableExpSet X μ = univ) (n : ℕ) :
    iteratedDeriv n (complexMGF X μ) 0 = (∫ u, X u ^ n ∂μ : ℝ) := by
  rw [iteratedDeriv_complexMGF (by simp [h]), ← integral_complex_ofReal]
  simp

private lemma cauchy (hx : integrableExpSet X μ = univ) (hy : integrableExpSet Y ν = univ)
    {R C : ℝ} (hR : 0 < R)
    (h : ∀ z : ℂ, ‖z‖ = R → ‖complexMGF X μ z - complexMGF Y ν z‖ ≤ C) (n : ℕ) :
    |(∫ u, X u ^ n ∂μ) - ∫ u, Y u ^ n ∂ν| ≤ n.factorial * C / R^n := by
  have dx := entire hx
  have dy := entire hy
  have b := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
    ((dx.sub dy).diffContOnCl (s := Metric.ball 0 R))
    (fun z hz => h z (by simpa [Metric.mem_sphere] using hz))
  rwa [iteratedDeriv_sub dx.contDiff.contDiffAt dy.contDiff.contDiffAt, extract hx, extract hy,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at b

end

private theorem via_wick {k n : ℕ} (hn : n ≤ k) (hB : 1 ≤ B) (hd : δ ∈ Icc 0 1)
    (h : Score B δ a V) :
    |(∫ z, chorus a z ^ n ∂fair q) - ∫ x, x ^ n ∂gaussianReal 0 V| ≤
      B^k * k.factorial * (4 * Real.exp 2) * δ := by
  have := lt_of_lt_of_le zero_lt_one hB
  have hx : integrableExpSet (chorus a) (fair q) = univ :=
    eq_univ_of_forall (fun _ => int_cpt (continuous_const.mul (chorus_continuous a)).rexp)
  refine (cauchy hx integrableExpSet_id_gaussianReal (by positivity) (mgf hB hd h) n).trans ?_
  rw [inv_pow, div_inv_eq_mul, mul_comm _ (B^n), ← mul_assoc, ← mul_assoc]
  have := hd.1
  have := Nat.factorial_le hn
  gcongr

private theorem via_phase {T H : ℝ} {k n : ℕ} (hn : n ≤ k) (hB : 1 ≤ B)
    (hd : δ ∈ Icc 0 1) (h : Score B δ a V) (hq : q.Valid) (hH : Real.exp (5*k*q.L) ≤ H) :
    |(∫ y, (song q a y).re ^ n ∂ordinates T H) - ∫ z, chorus a z ^ n ∂fair q| ≤
      B^k * 2 * δ := by
  have p := lt_of_lt_of_le (Real.exp_pos _) hH
  have b := lt_of_lt_of_le zero_lt_one hB
  have d := hd.1
  by_cases h0 : n = 0
  · have := prob_ord T p
    simp [h0]
    positivity
  have sm : ∑ j, ‖a j‖ ≤ Real.exp q.cap * (B * δ) := by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum (fun v _ => h.small v)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right q.pool_card (by positivity)
  have e : H⁻¹ * (Real.exp (n*q.cap) * Real.exp (n*q.cap)) ≤ 1 := by
    rw [inv_mul_le_one₀ p, ← Real.exp_add]
    refine le_trans (Real.exp_le_exp.mpr ?_) hH
    calc
      _ = (33/8)*n*q.L := by rw [Pitch.cap]; ring
      _ ≤ _ := by have := hq.L_pos; gcongr; norm_num
  refine (compare a p h.support n).trans
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) sm n)
      (by positivity)).trans ?_)
  calc
    _ = B^n * 2 * δ^n * (H⁻¹ * (Real.exp (n*q.cap) * Real.exp (n*q.cap))) := by
      rw [Real.exp_nat_mul, mul_pow, mul_pow]
      ring
    _ ≤ B^k * 2 * δ * 1 := by
      have : δ^n ≤ δ := pow_le_of_le_one d hd.2 h0
      gcongr
    _ = _ := mul_one _

/-- The scalar moment estimate from coefficient bounds. -/
theorem song_moment (k : ℕ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q : Pitch), q.Valid →
      ∀ T H : ℝ, Real.exp (5*k*q.L) ≤ H →
      ∀ δ ∈ Icc (0 : ℝ) 1,
      ∀ (a : q.Key → ℂ) (V : ℝ≥0), Score B δ a V →
      ∀ n : ℕ, n ≤ k →
        |(∫ y, (song q a y).re ^ n ∂ordinates T H) - ∫ x, x ^ n ∂gaussianReal 0 V| ≤ C * δ := by
  have := lt_of_lt_of_le zero_lt_one hB
  refine ⟨B^k * 2 + B^k * k.factorial * (4 * Real.exp 2), by positivity,
    fun _ hq _ _ hH _ hd _ _ h _ hn => ?_⟩
  rw [add_mul]
  exact (abs_sub_le ..).trans
    (add_le_add (via_phase hn hB hd h hq hH) (via_wick hn hB hd h))

end Phase
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir
