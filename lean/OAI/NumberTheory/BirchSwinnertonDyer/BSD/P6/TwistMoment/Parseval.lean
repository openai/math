module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Parseval and cusp nonvanishing

Integrating the product of two absolutely convergent Fourier series
(one conjugated) over a period gives the sum of the paired coefficients
(`cross_parseval`). The cusp form is nonzero somewhere on the positive
imaginary axis (`nonzero`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment

open Filter
open scoped Topology Real Complex

open MeasureTheory
open scoped ComplexConjugate

/-! ## Elementary Parseval -/

def emono (n : ℕ+) (x : ℝ) := cexp ((2*π*Complex.I*n)*x)

lemma emono_norm (n : ℕ+) (x : ℝ) : ‖emono n x‖ = 1 := by simp [emono, Complex.norm_exp]

lemma emono_zero (n : ℕ+) : emono n 0 = 1 := by simp [emono]

lemma orth (n m : ℕ+) :
    ∫ x in Set.Ioc 0 1, emono n x * conj (emono m x) = if m = n then 1 else 0 := by
  have ee (x : ℝ) : emono n x * conj (emono m x) =
      cexp ((n-m : ℂ)*(2*π*Complex.I)*x) := by
    simp [emono, map_ofNat, ← Complex.exp_conj, ← Complex.exp_add]
    ring_nf
  simp only [ee]
  split
  · subst m; simp
  · rename_i h
    have hne : (n-m : ℂ) ≠ 0 := sub_ne_zero.mpr (fun eq =>
      h (PNat.coe_inj.mp (by exact_mod_cast eq.symm)))
    rw [← intervalIntegral.integral_of_le zero_le_one,
      integral_exp_mul_complex (mul_ne_zero hne (by simp [Real.pi_ne_zero]))]
    simp [sub_mul, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I]

lemma cross_parseval {a b : ℕ+ → ℂ} {f f' : ℝ → ℂ}
    (hf : ∀ x, HasSum (fun n => a n * emono n x) (f x))
    (hf' : ∀ x, HasSum (fun n => b n * emono n x) (f' x)) :
    HasSum (fun n => a n * conj (b n)) (∫ x in Set.Ioc 0 1, f x * conj (f' x)) := by
  have ha : Summable a := by simpa [emono_zero] using (hf 0).summable
  have hb : Summable b := by simpa [emono_zero] using (hf' 0).summable
  let g (p : ℕ+ × ℕ+) (x : ℝ) := (a p.1 * conj (b p.2)) * (emono p.1 x * conj (emono p.2 x))
  have h (x) : HasSum (fun p => g p x) (f x * conj (f' x)) := by
    have hc := (hf' x).map (starRingEnd ℂ) Complex.continuous_conj
    refine ((hf x).mul hc (.of_norm ((hf x).summable.norm.mul_norm hc.summable.norm))).congr_fun
      fun p => ?_
    rw [Function.comp_apply, map_mul]; unfold g; ring
  have hi : HasSum (fun p => ∫ x in Set.Ioc 0 1, g p x)
      (∫ x in Set.Ioc 0 1, (f x * conj (f' x))) := by
    refine hasSum_integral_of_dominated_convergence (fun p _ => ‖a p.1‖ * ‖b p.2‖)
      (fun p => (by unfold g emono; fun_prop : Continuous (g p)).aestronglyMeasurable)
      (fun p => Eventually.of_forall fun x => by simp [g, emono_norm])
      (Eventually.of_forall fun _ => ha.norm.mul_of_nonneg hb.norm
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
      (integrable_const _) (Eventually.of_forall h)
  refine hi.prod_fiberwise fun n => ?_
  refine (hasSum_ite_eq n _).congr_fun fun m => ?_
  simp only [g, integral_const_mul, orth]
  split
  · subst m; rw [mul_one]
  · rw [mul_zero]

lemma parseval {a : ℕ+ → ℂ} {f : ℝ → ℂ}
    (hf : ∀ x, HasSum (fun n => a n * emono n x) (f x)) :
    HasSum (fun n => ‖a n‖^2) (∫ x in Set.Ioc 0 1, ‖f x‖^2) := by
  apply Complex.hasSum_ofReal.mp
  rw [← integral_complex_ofReal]
  simpa only [Complex.mul_conj', Complex.ofReal_pow] using cross_parseval hf hf

namespace Setup

variable (s : Setup) {y : ℝ}

def row (y x : ℝ) := s.f (x + y * Complex.I)

def term (y : ℝ) (n : ℕ+) := s.L n * cexp (ht n/2 - 2*π*n*y)

lemma row_sum (hy : 0 < y) (x : ℝ) :
    HasSum (fun n => s.term y n * emono n x) (s.row y x) := by
  refine (s.qexp (show 0 < ((x : ℂ) + y*Complex.I).im by simpa)).congr_fun fun n => ?_
  simp only [term, emono, fuse]
  congr 1
  linear_combination -2 * (π : ℂ) * n * y * Complex.I_sq

lemma term_summable (hy : 0 < y) : Summable (s.term y) :=
  (s.row_sum hy 0).summable.congr fun n => by rw [emono_zero, mul_one]

lemma term_norm (y : ℝ) (n : ℕ+) :
    ‖s.term y n‖ = ‖s.L n‖ * rexp (ht n/2 - 2*π*n*y) := by
  simp [term, Complex.norm_exp]

lemma row_cont (hy : 0 < y) : Continuous (s.row y) := by
  rw [show s.row y = fun x => ∑' n, s.term y n * emono n x from
    funext fun x => (s.row_sum hy x).tsum_eq.symm]
  exact continuous_tsum (fun n => by unfold emono; fun_prop) (s.term_summable hy).norm
    (fun n x => by simp [emono_norm])

/-! ## High in the cusp -/

lemma row_tail (hy : 1 ≤ y) (x : ℝ) :
    ‖s.row y x - s.term y 1 * emono 1 x‖ ≤
      (∑' n, ‖s.term 1 n‖) * rexp (-4*π*(y-1)) := by
  rw [← ((s.row_sum (by linarith : 0 < y) x).sub
    (hasSum_ite_eq (1 : ℕ+) (s.term y 1 * emono 1 x))).tsum_eq]
  refine tsum_of_norm_bounded ((s.term_summable one_pos).norm.hasSum.mul_right _) fun n => ?_
  split
  · subst n; rw [sub_self, norm_zero]; positivity
  · rename_i h
    rw [sub_zero, norm_mul, emono_norm, mul_one, term_norm, term_norm, mul_assoc ‖s.L n‖, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have hn : 2 ≤ (n : ℝ) := by
      have : n.val ≠ 1 := fun emono => h (PNat.coe_inj.mp emono)
      have := n.pos
      exact_mod_cast (by omega : 2 ≤ n.val)
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hy))]

lemma high_lower :
    ∃ H ≥ (1 : ℝ), ∀ y ≥ H, ∀ x, rexp (-(2*π*y)) / 2 ≤ ‖s.row y x‖ := by
  let C := ∑' n, ‖s.term 1 n‖
  have hc : 0 ≤ C := tsum_nonneg (fun _ => norm_nonneg _)
  refine ⟨2+C, by linarith, fun y hy x => ?_⟩
  have h : 2*C ≤ rexp (2*π*(y-2)) :=
    le_trans (by nlinarith [Real.two_le_pi]) (le_fee _)
  have hb : C * rexp (-4*π*(y-1)) ≤ rexp (-(2*π*y))/2 := by
    have := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-4*π*(y-1)))
    rw [← Real.exp_add, show 2*π*(y-2)+ -4*π*(y-1) = -(2*π*y) by ring] at this
    linarith
  have hd := (s.row_tail (by linarith : 1 ≤ y) x).trans hb
  have he : ‖s.term y 1 * emono 1 x‖ = rexp (-(2*π*y)) := by
    simp [emono_norm, term_norm, s.one]
  linarith [norm_sub_norm_le (s.term y 1 * emono 1 x) (s.row y x),
    norm_sub_rev (s.row y x) (s.term y 1 * emono 1 x)]

lemma nonzero : ∃ y : ℝ, 0 < y ∧ s.f (y*Complex.I) ≠ 0 := by
  obtain ⟨H, hH, h⟩ := s.high_lower
  refine ⟨H, by linarith, ?_⟩
  have hp : 0 < ‖s.row H 0‖ := lt_of_lt_of_le (by positivity) (h H le_rfl 0)
  simpa [row] using norm_pos_iff.mp hp

end Setup

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment
