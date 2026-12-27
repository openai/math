module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.Series
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Sum

/-!
# Affine substitution on monomials

Facts about the coefficient array for affine substitution (contravariant
pullback by `ζ ↦ z + r ζ`), and single-term series.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P3.Vol.Formal

section Bin

variable {𝕜 : Type*} [RCLike 𝕜]

@[simp] lemma bin_zero (z r : 𝕜) (m : ℕ) : bin z r m 0 = z^m := by simp [bin]

lemma bin_of_lt (z r : 𝕜) {m n : ℕ} (h : m < n) :
    bin z r m n = 0 := by simp [bin, Nat.choose_eq_zero_of_lt h]

@[simp] lemma bin_self (z r : 𝕜) (m : ℕ) : bin z r m m = r^m := by simp [bin]

lemma bin_zero_left (r : 𝕜) (m n : ℕ) :
    bin 0 r m n = if n = m then r^m else 0 := by
  rcases lt_trichotomy n m with h|rfl|h
  · simp [h.ne, bin, zero_pow (Nat.sub_ne_zero_of_lt h)]
  · simp
  · simp [h.ne', bin_of_lt _ _ h]

lemma sum_norm_bin_mul (z r : 𝕜) (m : ℕ) (a : ℝ) :
    ∑ n ∈ Finset.range (m+1), ‖bin z r m n‖ * a^n =
      (‖z‖ + ‖r‖ * a)^m := by
  rw [add_comm ‖z‖, add_pow]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [bin, mul_pow]
  ring

lemma sum_norm_bin (z r : 𝕜) (m : ℕ) :
    ∑ n ∈ Finset.range (m+1), ‖bin z r m n‖ = (‖z‖ + ‖r‖)^m := by
  simpa using sum_norm_bin_mul z r m 1

lemma norm_bin_mul_le (z r : 𝕜) (m n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ‖bin z r m n‖ * a^n ≤ (‖z‖ + ‖r‖ * a)^m := by
  rcases lt_or_ge m n with h|h
  · rw [bin_of_lt _ _ h, norm_zero, zero_mul]
    positivity
  · rw [← sum_norm_bin_mul]
    exact Finset.single_le_sum (f := fun i => ‖bin z r m i‖ * a^i)
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

lemma norm_bin_le (z r : 𝕜) (m n : ℕ) :
    ‖bin z r m n‖ ≤ (‖z‖ + ‖r‖)^m := by
  simpa using norm_bin_mul_le z r m n (a := 1) zero_le_one

open Polynomial

private lemma aff_pow (z r : 𝕜) (p : 𝕜[X]) (m : ℕ) :
    (C z + C r * p)^m =
      ∑ n ∈ Finset.range (m+1), C (bin z r m n) * p^n := by
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [mul_pow, bin, map_mul, map_pow, map_natCast]
  ring

private lemma aff_coeff (z r : 𝕜) (m n : ℕ) :
    ((C z + C r * X)^m).coeff n = bin z r m n := by
  rw [aff_pow, finsetSum_coeff]
  simp [coeff_C_mul, coeff_X_pow]
  intro h
  exact (bin_of_lt _ _ h).symm

lemma bin_add (z r : 𝕜) (i j n : ℕ) :
    bin z r (i+j) n =
      ∑ p ∈ Finset.antidiagonal n, bin z r i p.1 * bin z r j p.2 := by
  simp only [← aff_coeff]
  rw [pow_add, coeff_mul]

lemma bin_comp (z r y a : 𝕜) (m n : ℕ) :
    ∑ i ∈ Finset.range (m+1), bin z r m i * bin y a i n =
      bin (z + r*y) (r*a) m n := by
  conv_rhs =>
    rw [← aff_coeff, map_add, map_mul, map_mul, mul_assoc, add_assoc, ← mul_add,
      aff_pow, finsetSum_coeff]
    simp only [coeff_C_mul, aff_coeff]

lemma bin_succ (z r : 𝕜) (m n : ℕ) :
    bin z r (m+1) (n+1) =
      z * bin z r m (n+1) + r * bin z r m n := by
  simp only [← aff_coeff]
  rw [pow_succ', add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul]

end Bin

section

variable {C : Type*} [Category C] [Preadditive C] {X Y Z : C}

/-- Single-term series of stated degree. -/
def monomial (m : ℕ) (f : X ⟶ Y) : Series X Y :=
  fun n => if n = m then f else 0

lemma monomial_apply (m : ℕ) (f : X ⟶ Y) (n : ℕ) :
    monomial m f n = if n = m then f else 0 := rfl

@[simp] lemma monomial_apply_self (m : ℕ) (f : X ⟶ Y) : monomial m f m = f := by
  simp [monomial_apply]

lemma monomial_zero_deg (f : X ⟶ Y) : monomial 0 f = const f := rfl

@[simp] lemma monomial_zero (m : ℕ) : monomial m (0 : X ⟶ Y) = 0 := by
  ext; simp [monomial_apply]

lemma monomial_comp_apply (m : ℕ) (f : X ⟶ Y) (g : Series Y Z) (n : ℕ) :
    (monomial m f ≫ g) n = if m ≤ n then f ≫ g (n-m) else 0 := by
  simp_rw [comp_apply, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [monomial_apply, ite_comp]

lemma monomial_comp_monomial (i j : ℕ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    monomial i f ≫ monomial j g = monomial (i+j) (f ≫ g) := by
  ext n
  simp [monomial_comp_apply, monomial_apply, comp_ite]
  grind

lemma comp_monomial_apply (f : Series X Y) (m : ℕ) (g : Y ⟶ Z) (n : ℕ) :
    (f ≫ monomial m g) n = if m ≤ n then f (n-m) ≫ g else 0 := by
  rw [comp_apply, ← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [monomial_apply, comp_ite]

lemma sum_monomial_apply (s : Finset ℕ) (f : Series X Y) (n : ℕ) :
    (∑ m ∈ s, monomial m (f m)) n = if n ∈ s then f n else 0 := by
  simp [monomial_apply]

variable [CostCat C]

lemma hasSum_monomial (f : Series X Y) :
    HasSum (fun n => monomial n (f n)) f := by
  rw [hasSum_iff]
  intro n
  refine (hasSum_ite_eq n (f n)).congr_fun fun i => ?_
  by_cases h : i = n
  · simp [h]
  · simp [monomial_apply, h, Ne.symm h]

variable {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C]

lemma center_monomial (m : ℕ) (f : X ⟶ Y) (z r : 𝕜) (n : ℕ) :
    center (monomial m f) z r n = bin z r m n • f := by
  rw [center_apply, tsum_eq_single m]
  · simp
  · intro i hi; simp [monomial_apply, hi]

lemma center_comp_monomial (i j : ℕ) (f : X ⟶ Y) (g : Y ⟶ Z) (z r : 𝕜) :
    center (monomial i f ≫ monomial j g) z r =
      center (monomial i f) z r ≫ center (monomial j g) z r := by
  ext
  rw [monomial_comp_monomial, center_monomial, bin_add, comp_apply]
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [center_monomial, center_monomial, Linear.smul_comp, Linear.comp_smul, mul_smul]

lemma center_center_monomial (m : ℕ) (f : X ⟶ Y) (z r y a : 𝕜) :
    center (center (monomial m f) z r) y a =
      center (monomial m f) (z + r*y) (r*a) := by
  ext
  rw [center_apply, center_monomial, ← bin_comp, Finset.sum_smul,
    tsum_eq_sum (s := Finset.range (m+1))]
  · refine Finset.sum_congr rfl fun _ _ => ?_
    rw [center_monomial, smul_smul, mul_comm]
  · intro i hi
    simp [center_monomial, bin_of_lt _ _ (show m < i by simpa using hi)]

end
end BSD.P3.Vol.Formal

end
end OAI.NumberTheory.BirchSwinnertonDyer
