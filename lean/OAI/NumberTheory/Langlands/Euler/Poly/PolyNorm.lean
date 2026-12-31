module

public import OAI.NumberTheory.Langlands.Euler.Norm
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Coefficient norm bounds in one variable
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Euler.Poly
open Polynomial
open scoped CoeffNorm
open Set Filter Topology

variable {p q : ℂ[X]} {d : ℕ} {r : ℝ}

theorem norm_C (a : ℂ) : ‖C a‖ = ‖a‖ := by
  apply le_antisymm
  · rw [norm_le_iff_poly]
    intro n
    cases n <;> simp
  · simpa using norm_coeff_le_poly (C a) 0

theorem norm_poly_one : ‖(1 : ℂ[X])‖ = 1 := by simpa using norm_C 1

theorem norm_mul_X (p : ℂ[X]) : ‖p * X‖ = ‖p‖ := by
  apply le_antisymm <;> rw [norm_le_iff_poly]
  · intro n
    cases n with
    | zero => simp
    | succ n => rw [coeff_mul_X]; exact norm_coeff_le_poly ..
  · intro n
    rw [← coeff_mul_X]
    exact norm_coeff_le_poly ..

theorem norm_mul_X_pow (p : ℂ[X]) (n : ℕ) : ‖p * X ^ n‖ = ‖p‖ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, norm_mul_X, ih]

theorem norm_C_mul (a : ℂ) (p : ℂ[X]) : ‖C a * p‖ = ‖a‖ * ‖p‖ := by
  rw [← smul_eq_C_mul, norm_smul]

theorem norm_mul_bound (hp : p.natDegree ≤ d) (q : ℂ[X]) :
    ‖p * q‖ ≤ (d + 1 : ℝ) * ‖p‖ * ‖q‖ := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp), Finset.sum_mul]
  rw [mul_assoc]
  calc
    _ ≤ ∑ _k ∈ Finset.range (d + 1), ‖p‖ * ‖q‖ := by
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [mul_right_comm, norm_mul_X_pow, norm_C_mul]
      exact mul_le_mul_of_nonneg_right (norm_coeff_le_poly p i) (norm_nonneg _)
    _ = _ := by simp

theorem norm_derivative (hp : p.natDegree ≤ d) :
    ‖derivative p‖ ≤ d * ‖p‖ := by
  rw [norm_le_iff_poly]
  intro n
  rw [coeff_derivative, norm_mul]
  by_cases h : n < d
  · rw [mul_comm (d : ℝ)]
    refine mul_le_mul (norm_coeff_le_poly p _) ?_ (norm_nonneg _) (norm_nonneg _)
    rw [← Nat.cast_add_one, Complex.norm_natCast]
    exact_mod_cast h
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]
    positivity

@[fun_prop] theorem continuous_C : Continuous (C : ℂ → ℂ[X]) :=
  (isometry_iff_dist_eq.mpr fun z w => by rw [dist_eq_norm, ← map_sub, norm_C, dist_eq_norm]).continuous

@[fun_prop] theorem continuous_coeff (n : ℕ) : Continuous (fun p : ℂ[X] => p.coeff n) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun p q => by
    rw [dist_eq_norm, ← coeff_sub, dist_eq_norm]
    simpa using norm_coeff_le_poly (p-q) n).continuous

theorem continuous_C_mul (p : ℂ[X]) : Continuous (fun a : ℂ => C a * p) := by
  simp_rw [← smul_eq_C_mul]
  fun_prop

theorem continuous_mul_const_poly (q : ℂ[X]) : Continuous (fun p => p * q) := by
  refine (LipschitzWith.of_dist_le_mul
    (K := ⟨(q.natDegree + 1 : ℝ) * ‖q‖, by positivity⟩) ?_).continuous
  intro x y
  rw [dist_eq_norm, ← sub_mul, dist_eq_norm, mul_comm (x - y)]
  exact norm_mul_bound le_rfl _

theorem continuous_const_mul_poly (p : ℂ[X]) : Continuous (fun q => p * q) := by
  simpa only [mul_comm _ p] using continuous_mul_const_poly p

@[expose] def chop (d : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ Finset.range (d+1), C (p.coeff i) * X ^ i

theorem coeff_chop (d : ℕ) (p : ℂ[X]) (i : ℕ) :
    (chop d p).coeff i = if i ≤ d then p.coeff i else 0 := by
  simp [chop]

theorem degree_chop (d : ℕ) (p : ℂ[X]) : (chop d p).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_chop, ite_eq_right (not_le.mpr hi)]

theorem chop_eq (hp : p.natDegree ≤ d) : chop d p = p :=
  (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)).symm

@[fun_prop] theorem continuous_chop (d : ℕ) : Continuous (chop d) :=
  continuous_finsetSum _ fun i _ => (continuous_C_mul _).comp (continuous_coeff i)

theorem closed_degree (d : ℕ) : IsClosed {p : ℂ[X] | p.natDegree ≤ d} := by
  have e : {p : ℂ[X] | p.natDegree ≤ d} = {p | chop d p = p} :=
    Set.ext fun p => ⟨fun h => chop_eq h, fun h => by
      change p.natDegree ≤ d
      rw [← show chop d p = p from h]; exact degree_chop d p⟩
  rw [e]
  exact isClosed_eq (continuous_chop d) continuous_id

/-- Bound on all coefficients above the target degree. -/
@[expose] def High (p : ℂ[X]) (d : ℕ) (r : ℝ) :=
  ∀ i, d < i → ‖p.coeff i‖ ≤ r

theorem High.nonneg (h : High p d r) : 0 ≤ r :=
  (norm_nonneg _).trans (h _ (Nat.lt_succ_self _))

theorem High.norm_sub_chop (h : High p d r) : ‖p - chop d p‖ ≤ r := by
  rw [norm_le_iff_poly]
  intro i
  rw [coeff_sub, coeff_chop]
  split
  · simpa using h.nonneg
  · rename_i hi
    simpa using h i (lt_of_not_ge hi)

theorem high_of_approx (q : ℂ[X]) (hq : q.natDegree ≤ d) (h : ‖p - q‖ ≤ r) :
    High p d r := by
  intro i hi
  have le := (norm_coeff_le_poly (p - q) i).trans h
  rwa [coeff_sub, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hi), sub_zero] at le

theorem high_zero_iff : High p d 0 ↔ p.natDegree ≤ d := by
  simp [High, natDegree_le_iff_coeff_eq_zero]

theorem degree_chop_of_le {n : ℕ} (hp : p.natDegree ≤ n) (d : ℕ) :
    (chop d p).natDegree ≤ n := by
  rcases le_total d n with h | h
  · exact (degree_chop d p).trans h
  · rwa [chop_eq (hp.trans h)]

/-- Uniform bound for finite coefficient sums. -/
@[expose] def cost (d : ℕ) (R : ℝ) : ℝ :=
  (d + 1 : ℝ) * (max 1 R) ^ d

theorem cost_pos (d : ℕ) (R : ℝ) : 0 < cost d R := by
  unfold cost; positivity

theorem norm_linear_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : ℂ[X] →ₗ[ℂ] E) {M : ℝ} (h : ∀ i ≤ d, ‖L (X^i)‖ ≤ M) (hp : p.natDegree ≤ d) :
    ‖L p‖ ≤ (d + 1 : ℝ) * M * ‖p‖ := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp), map_sum]
  calc
    _ ≤ ∑ _i ∈ Finset.range (d+1), ‖p‖ * M := by
      refine norm_sum_le_of_le _ fun i hi => ?_
      rw [← smul_eq_C_mul, map_smul, norm_smul]
      exact mul_le_mul (norm_coeff_le_poly ..) (h i (by simpa using hi)) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem norm_eval (hp : p.natDegree ≤ d) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖p.eval z‖ ≤ cost d R * ‖p‖ := by
  apply norm_linear_le (Polynomial.leval z) _ hp
  intro i hi
  change ‖(X^i).eval z‖ ≤ _
  rw [eval_pow, eval_X, norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hz.trans (le_max_right _ _)) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) hi)

end OAI.NumberTheory.Langlands.Euler.Poly

end

/-!
# Affine renormalization of univariate polynomials
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Euler.Poly
open Polynomial
open scoped CoeffNorm

/-- Zoom to center `a` and scale `b`. -/
@[expose] def zoom (a b : ℂ) : ℂ[X] →ₐ[ℂ] ℂ[X] :=
  aeval (C a + C b * X)

variable {d k : ℕ} {p : ℂ[X]} {a b : ℂ} {R r : ℝ}

theorem zoom_eq (a b : ℂ) (p : ℂ[X]) : zoom a b p = p.comp (C a + C b * X) := rfl

@[simp] theorem zoom_C (a b c : ℂ) : zoom a b (C c) = C c := by simp [zoom_eq]

@[simp] theorem zoom_X (a b : ℂ) : zoom a b X = C a + C b * X := by simp [zoom_eq]

theorem eval_zoom (a b : ℂ) (p : ℂ[X]) (z : ℂ) :
    (zoom a b p).eval z = p.eval (a + b * z) := by simp [zoom_eq]

@[simp] theorem zoom_id (p : ℂ[X]) : zoom 0 1 p = p := by simp [zoom_eq]

theorem zoom_zoom (a b c e : ℂ) (p : ℂ[X]) :
    zoom c e (zoom a b p) = zoom (a + b * c) (b * e) p := by
  have h : (zoom c e).comp (zoom a b) = zoom (a + b * c) (b * e) := by
    apply Polynomial.algHom_ext
    simp [mul_add, mul_assoc, add_assoc]
  exact DFunLike.congr_fun h p

theorem zoom_unzoom (a : ℂ) (hb : b ≠ 0) (p : ℂ[X]) :
    zoom (-a / b) b⁻¹ (zoom a b p) = p := by
  rw [zoom_zoom, mul_inv_cancel₀ hb, mul_div_cancel₀ _ hb, add_neg_cancel, zoom_id]

theorem zoom_factor (a c e : ℂ) (hb : b ≠ 0) (p : ℂ[X]) :
    zoom ((c-a)/b) (e/b) (zoom a b p) = zoom c e p := by
  rw [zoom_zoom, mul_div_cancel₀ _ hb, mul_div_cancel₀ _ hb, add_sub_cancel]

theorem degree_zoom (hp : p.natDegree ≤ d) (a b : ℂ) :
    (zoom a b p).natDegree ≤ d := by
  rw [zoom_eq]
  refine natDegree_comp_le.trans ?_
  have h : (C a + C b * X).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_mul_le.trans (by simp)
  simpa using Nat.mul_le_mul hp h

theorem derivative_zoom (a b : ℂ) (p : ℂ[X]) :
    derivative (zoom a b p) = C b * zoom a b (derivative p) := by
  rw [zoom_eq, derivative_comp, zoom_eq]
  simp

@[simp] theorem coeff_zero_zoom (a b : ℂ) (p : ℂ[X]) :
    (zoom a b p).coeff 0 = p.eval a := by
  rw [coeff_zero_eq_eval_zero, eval_zoom, mul_zero, add_zero]

theorem coeff_one_zoom (a b : ℂ) (p : ℂ[X]) :
    (zoom a b p).coeff 1 = b * (derivative p).eval a := by
  have h : (derivative (zoom a b p)).coeff 0 = (zoom a b p).coeff 1 := by rw [coeff_derivative]; simp
  rw [← h, derivative_zoom, coeff_C_mul, coeff_zero_zoom]

theorem coeff_zoom_zero (b : ℂ) (p : ℂ[X]) (i : ℕ) :
    (zoom 0 b p).coeff i = p.coeff i * b^i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial j c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, zoom_C, map_pow, zoom_X, map_zero,
      zero_add, mul_pow, ← map_pow, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow,
      coeff_C_mul_X_pow]
    split
    · subst j; rfl
    · rw [zero_mul]

theorem coeff_zoom_mul (a b c : ℂ) (p : ℂ[X]) (i : ℕ) :
    (zoom a (b*c) p).coeff i = (zoom a b p).coeff i * c^i := by
  simpa [zoom_zoom] using coeff_zoom_zero c (zoom a b p) i

theorem norm_affine_mul (a b : ℂ) (p : ℂ[X]) :
    ‖(C a + C b * X) * p‖ ≤ (‖a‖ + ‖b‖) * ‖p‖ := by
  rw [add_mul, mul_right_comm (C b), add_mul]
  apply (norm_add_le ..).trans
  rw [norm_C_mul, norm_mul_X, norm_C_mul]

theorem norm_affine_pow (a b : ℂ) (n : ℕ) :
    ‖(C a + C b * X)^n‖ ≤ (‖a‖ + ‖b‖)^n := by
  induction n with
  | zero => simp [norm_poly_one]
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact (norm_affine_mul ..).trans (mul_le_mul_of_nonneg_left ih (by positivity))

theorem norm_zoom (hp : p.natDegree ≤ d) (h : ‖a‖ + ‖b‖ ≤ R) :
    ‖zoom a b p‖ ≤ cost d R * ‖p‖ := by
  apply norm_linear_le (zoom a b).toLinearMap _ hp
  intro i hi
  change ‖zoom a b _‖ ≤ _
  rw [map_pow, zoom_X]
  refine (norm_affine_pow a b i).trans ?_
  exact (pow_le_pow_left₀ (by positivity) (h.trans (le_max_right _ _)) i).trans
    (pow_le_pow_right₀ (le_max_left _ _) hi)

theorem High.zoom_bound (high : High p k r) (hp : p.natDegree ≤ d) (h : ‖a‖ + ‖b‖ ≤ R) :
    High (zoom a b p) k (cost d R * r) := by
  refine high_of_approx _ (degree_zoom (degree_chop k p) a b) ?_
  rw [← map_sub]
  refine (norm_zoom (d := d) ?_ h).trans ?_
  · exact (natDegree_sub_le ..).trans (max_le hp (degree_chop_of_le hp k))
  · exact mul_le_mul_of_nonneg_left high.norm_sub_chop (cost_pos d R).le

theorem zoom_norm_factor (hp : p.natDegree ≤ d) (hb : b ≠ 0)
    {c e : ℂ} (hr : ‖c - a‖ + ‖e‖ ≤ R * ‖b‖) :
    ‖zoom c e p‖ ≤ cost d R * ‖zoom a b p‖ := by
  rw [← zoom_factor a c e hb]
  apply norm_zoom (degree_zoom hp a b)
  rw [norm_div, norm_div, ← add_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr hb)).mpr hr

theorem High.zoom_factor_bound (high : High (zoom a b p) k r)
    (hp : p.natDegree ≤ d) (hb : b ≠ 0)
    {c e : ℂ} (hr : ‖c - a‖ + ‖e‖ ≤ R * ‖b‖) :
    High (zoom c e p) k (cost d R * r) := by
  rw [← zoom_factor a c e hb]
  apply high.zoom_bound (degree_zoom hp a b)
  rw [norm_div, norm_div, ← add_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr hb)).mpr hr

end OAI.NumberTheory.Langlands.Euler.Poly

end

/-!
# Local polynomial estimates
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Euler.Poly
open Polynomial
open scoped CoeffNorm

variable {p : ℂ[X]} {d : ℕ} {R : ℝ} {a b z : ℂ}

theorem norm_tail_eval (hp : p.natDegree ≤ d) (k : ℕ) (hz : ‖z‖ ≤ R) :
    ‖(p - chop k p).eval z‖ ≤ cost d R * ‖p‖ * ‖z‖^(k+1) := by
  have hd := (natDegree_sub_le ..).trans (max_le hp (degree_chop_of_le hp k))
  rw [(p - chop k p).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd), eval_finsetSum]
  calc
    _ ≤ ∑ _i ∈ Finset.range (d+1), ‖p‖ * ((max 1 R)^d * ‖z‖^(k+1)) := by
      refine norm_sum_le_of_le _ fun i hi => ?_
      rw [coeff_sub, coeff_chop, eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow]
      split
      · rw [sub_self, norm_zero, zero_mul]; positivity
      rename_i h
      rw [sub_zero]
      refine mul_le_mul (norm_coeff_le_poly ..) ?_ (by positivity) (norm_nonneg _)
      have hi : i ≤ d := by simpa using hi
      calc
        _ = ‖z‖^(i-(k+1)) * ‖z‖^(k+1) := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (pow_le_pow_left₀ (norm_nonneg _) (hz.trans (le_max_right _ _)) _).trans
            (pow_le_pow_right₀ (le_max_left _ _) (by omega))
    _ = _ := by simp [cost]; ring

theorem chop_zero (p : ℂ[X]) : chop 0 p = C (p.coeff 0) := by simp [chop]

theorem chop_one (p : ℂ[X]) : chop 1 p = C (p.coeff 0) + C (p.coeff 1) * X := by
  simp [chop, Finset.sum_range_succ]

theorem norm_eval_sub_zoom (hp : p.natDegree ≤ d) (a b : ℂ) (hz : ‖z‖ ≤ R) :
    ‖p.eval (a + b*z) - p.eval a‖ ≤ cost d R * ‖zoom a b p‖ * ‖z‖ := by
  have h := norm_tail_eval (degree_zoom hp a b) 0 hz
  rwa [eval_sub, chop_zero, eval_C, eval_zoom, coeff_zero_zoom, zero_add, pow_one] at h

theorem norm_eval_remainder_zoom (hp : p.natDegree ≤ d) (a b : ℂ) (hz : ‖z‖ ≤ R) :
    ‖p.eval (a + b*z) - p.eval a - b * (derivative p).eval a * z‖ ≤
      cost d R * ‖zoom a b p‖ * ‖z‖^2 := by
  have h := norm_tail_eval (degree_zoom hp a b) 1 hz
  rwa [eval_sub, chop_one, eval_add, eval_mul, eval_C, eval_C, eval_X, eval_zoom,
    coeff_zero_zoom, coeff_one_zoom, ← sub_sub] at h

@[expose] def lipCost (d : ℕ) (R : ℝ) : ℝ := cost d (2*R) * cost d (R+1)

theorem lipCost_pos (d : ℕ) (R : ℝ) : 0 < lipCost d R := mul_pos (cost_pos ..) (cost_pos ..)

theorem norm_eval_sub (hp : p.natDegree ≤ d) (ha : ‖a‖ ≤ R) (hz : ‖z‖ ≤ R) :
    ‖p.eval z - p.eval a‖ ≤ lipCost d R * ‖p‖ * ‖z - a‖ := by
  have e : ‖z - a‖ ≤ 2*R := (norm_sub_le ..).trans (by linarith)
  have h := norm_eval_sub_zoom hp a 1 e
  rw [one_mul, add_sub_cancel] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [lipCost, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_zoom hp (by simpa)) (cost_pos ..).le

theorem norm_eval_remainder (hp : p.natDegree ≤ d) (ha : ‖a‖ ≤ R) (hz : ‖z‖ ≤ R) :
    ‖p.eval z - p.eval a - (derivative p).eval a * (z - a)‖ ≤
      lipCost d R * ‖p‖ * ‖z - a‖^2 := by
  have e : ‖z - a‖ ≤ 2*R := (norm_sub_le ..).trans (by linarith)
  have h := norm_eval_remainder_zoom hp a 1 e
  rw [one_mul, add_sub_cancel, one_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [lipCost, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_zoom hp (by simpa)) (cost_pos ..).le

end OAI.NumberTheory.Langlands.Euler.Poly

end
