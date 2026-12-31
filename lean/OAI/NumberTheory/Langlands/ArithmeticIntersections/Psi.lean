module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Uniform finite mean on types
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {ι : Type*}

/-- Uniform mean; used on nonempty finite types. -/
def favg (f : ι → ℝ) : ℝ := (∑ᶠ i, f i) / Nat.card ι

lemma favg_eq [Fintype ι] (f : ι → ℝ) :
    favg f = (∑ i, f i) / Fintype.card ι := by
  rw [favg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]

variable [Finite ι]

lemma favg_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : favg f ≤ favg g := by
  let := Fintype.ofFinite ι
  rw [favg_eq, favg_eq]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

lemma favg_nonneg {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ favg f := by
  let := Fintype.ofFinite ι
  rw [favg_eq]
  exact div_nonneg (Finset.sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

lemma favg_add (f g : ι → ℝ) : favg (fun i => f i + g i) = favg f + favg g := by
  let := Fintype.ofFinite ι
  simp only [favg_eq, Finset.sum_add_distrib, add_div]

lemma favg_mul (c : ℝ) (f : ι → ℝ) : favg (fun i => c * f i) = c * favg f := by
  let := Fintype.ofFinite ι
  rw [favg_eq, favg_eq, ← Finset.mul_sum, mul_div_assoc]

variable [Nonempty ι]

@[simp] lemma favg_const (c : ℝ) : favg (fun _ : ι => c) = c := by
  let := Fintype.ofFinite ι
  have : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [favg_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ this]

lemma favg_le {f : ι → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) : favg f ≤ c :=
  (favg_mono (g := fun _ => c) h).trans_eq (favg_const _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

/-!
# Exponential dual charges
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Psi

open MeasureTheory

variable {ι : Type*}

def env (H b : ι → ℝ) (z : ℝ) : ℝ := max 0 (⨆ i, z * H i - b i)

def charge (H b : ι → ℝ) : ℝ := ∫ z in Set.Ioi 0, Real.exp (-z) * env H b z

lemma env_nonneg (H b : ι → ℝ) (z : ℝ) : 0 ≤ env H b z := le_max_left ..

lemma charge_nonneg (H b : ι → ℝ) : 0 ≤ charge H b :=
  integral_nonneg fun z => mul_nonneg (Real.exp_pos _).le (env_nonneg H b z)

lemma le_env [Finite ι] (H b : ι → ℝ) (z : ℝ) (i : ι) :
    z * H i - b i ≤ env H b z :=
  le_trans (le_ciSup (f := fun j => z * H j - b j)
    (Set.finite_range _).bddAbove i) (le_max_right ..)

lemma env_le [Nonempty ι] {H b : ι → ℝ} {z c : ℝ} (hz : 0 ≤ c)
    (h : ∀ i, z * H i - b i ≤ c) : env H b z ≤ c :=
  max_le hz (ciSup_le h)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Psi
