module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ProfileTools

/-!
# Affine bounds on activation surplus

Polynomials and Frobenius in first-digit profiles.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

namespace DigitCutData

open DigitRing Polynomial
open scoped RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime] {A : Type 1} [NormedCommRing A]
  [NormedAlgebra (Cp p) A] [NormPowClass A] [NormOneClass A]
  [CompleteSpace A] [IsUltrametricDist A]
variable {S : DigitCutData p Plane A}
local notation "W" => DigitRing p A

/-- An affine lower bound on the first-digit profile. -/
def Bonus (S : DigitCutData p Plane A) (v : Plane) (b : ℝ) (x : W) : Prop :=
  ∀ q, ENNReal.ofReal (⟪v,q⟫ + b) ≤ S.digitProfile 1 x q

namespace Bonus

variable {v : Plane} {b c : ℝ} {x y : DigitRing p A}

lemma mono (hx : S.Bonus v b x) (hc : c ≤ b) : S.Bonus v c x := fun q =>
  (ENNReal.ofReal_le_ofReal (add_le_add le_rfl hc)).trans (hx q)

variable [DigitLaws]

lemma zero : S.Bonus v b 0 := fun q => by rw [S.digitProfile_zero]; exact le_top

lemma scalar (r : AinfC p) : S.Bonus v 0 (algebraMap _ W r) := by
  intro q
  by_cases h : q = 0
  · simp [h]
  · rw [S.digitProfile_scalar _ _ h]; exact le_top

lemma add (hx : S.Bonus v b x) (hy : S.Bonus v b y) :
    S.Bonus v b (x+y) := fun q =>
  (le_min (hx q) (hy q)).trans (S.digitProfile_add ..)

lemma mul (hx : S.Bonus v b x) (hy : S.Bonus v c y) :
    S.Bonus v (b+c) (x*y) := S.profile_affine_mul hx hy

lemma mul_left (hx : S.Bonus v b x) (hy : S.Bonus v 0 y) :
    S.Bonus v b (y*x) := by simpa only [zero_add] using hy.mul hx

lemma mul_right (hx : S.Bonus v b x) (hy : S.Bonus v 0 y) :
    S.Bonus v b (x*y) := by simpa only [add_zero] using hx.mul hy

lemma pow (hx : S.Bonus v b x) (n : ℕ) : S.Bonus v (n*b) (x^n) := by
  induction n with
  | zero =>
    simpa only [map_one, Nat.cast_zero, zero_mul, pow_zero] using
      scalar (S := S) (v := v) 1
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

lemma pow_zero' (hx : S.Bonus v 0 x) (n : ℕ) : S.Bonus v 0 (x^n) := by
  simpa only [mul_zero] using hx.pow n

lemma sum {ι : Type} {f : ι → W} {s : Finset ι} (h : ∀ i ∈ s, S.Bonus v b (f i)) :
    S.Bonus v b (∑ i ∈ s, f i) :=
  fun q => S.le_digitProfile_sum 1 (fun i hi => h i hi q)

lemma eval_degree (hx : S.Bonus v b x) (hb : b ≤ 0)
    (P : (AinfC p)[X]) {M} (h : P.natDegree ≤ M) :
    S.Bonus v (M*b) (aeval x P) := by
  rw [aeval_eq_sum_range]
  refine sum fun i hi => ?_
  rw [Algebra.smul_def]
  have him : i ≤ M := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans h
  exact ((hx.pow i).mul_left (scalar _)).mono
    (mul_le_mul_of_nonpos_right (by exact_mod_cast him) hb)

lemma eval (hx : S.Bonus v 0 x) (P : (AinfC p)[X]) :
    S.Bonus v 0 (aeval x P) := by
  simpa only [mul_zero] using hx.eval_degree le_rfl P le_rfl

/-- Surplus on a weighted difference passes to polynomials. -/
lemma eval_sub {z : W} (h : S.Bonus v b (z*(x-y)))
    (hx : S.Bonus v 0 x) (hy : S.Bonus v 0 y)
    (P : (AinfC p)[X]) :
    S.Bonus v b (z * (aeval x P - aeval y P)) := by
  have hp (i : ℕ) : S.Bonus v b (z * (x^i - y^i)) := by
    induction i with
    | zero => simpa only [pow_zero, sub_self, mul_zero] using zero (S := S) (v := v) (b := b)
    | succ i ih =>
      rw [pow_succ, pow_succ,
        show z * (x^i * x - y^i * y) =
          z * (x-y) * x^i + z * (x^i - y^i) * y by ring]
      exact (h.mul_right (hx.pow_zero' _)).add (ih.mul_right hy)
  rw [aeval_eq_sum_range, aeval_eq_sum_range, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply sum
  intro i _
  rw [← smul_sub, Algebra.smul_def, mul_left_comm]
  exact (hp i).mul_left (scalar _)

lemma idem_pow (h : S.Bonus v b (x * (x-1))) (hx : S.Bonus v 0 x)
    {n : ℕ} (hn : 0 < n) :
    S.Bonus v b (x^n - x) := by
  induction n, hn using Nat.le_induction with
  | base => rw [pow_one, sub_self]; exact zero
  | succ n _ ih =>
    rw [pow_succ, show x^n*x-x = (x^n-x)*x + x*(x-1) by ring]
    exact (ih.mul_right hx).add h

/-- Given an approximate idempotent in the surplus sense, pull back a
pointwise surplus a factor p in frequency. -/
lemma back (h : S.Bonus v b (x * (x-1))) (hx : S.Bonus v 0 x)
    {q} (hq : ENNReal.ofReal (⟪v,(p : ℝ) • q⟫ + b) ≤ S.digitProfile 1 x ((p : ℝ) • q)) :
    ENNReal.ofReal (⟪v,q⟫ + b/p) ≤ S.digitProfile 1 x q := by
  have hp := (Fact.out : p.Prime).pos
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [← S.ofReal_le_digitProfile_phi_zpow 1, zpow_one, zpow_one,
    S.digitProfile_congr _ _ (y := x^p) (by rw [pow_one]; exact phi_mod _)]
  rw [mul_add, mul_div_cancel₀ _ hp', ← real_inner_smul_right]
  have h₁ := (le_min (h.idem_pow hx hp ((p : ℝ) • q)) hq).trans (S.digitProfile_add ..)
  rwa [sub_add_cancel] at h₁

end Bonus

end DigitCutData
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
