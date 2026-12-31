module

public import Mathlib.RingTheory.PowerSeries.Exp
public import OAI.NumberTheory.Langlands.AG.Op.HomogeneousPart
public import OAI.NumberTheory.Langlands.AG.Duality
public import OAI.NumberTheory.Langlands.AG.Cohomology
import Mathlib.Algebra.Ring.GeomSum

/-!
Normalization identities via scaling. No denominators in the coefficient algebra are
needed except rational numbers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Todd
open PowerSeries Finset

variable {R : Type*} [CommRing R] [Algebra ℚ R]
variable {p : ℕ} {v : R}

/-- The inverse Todd series for a tangent root `-v` (with variable for codimension). -/
def factor (v : R) : R⟦X⟧ :=
  mk fun n ↦ v ^ n * algebraMap ℚ R (1 / (n+1).factorial)

private lemma invariant (hp : 1 < p) (f : R⟦X⟧)
    (init : constantCoeff f = 1) (eq : rescale (p : R) f = f) : f = 1 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simpa using init
  | succ n =>
    have h : IsUnit ((p : R) ^ (n+1) - 1) := by
      have : IsUnit ((p : ℚ) ^ (n+1) - 1) :=
        IsUnit.mk0 _ (sub_ne_zero.mpr (one_lt_pow₀ (by exact_mod_cast hp) (by omega)).ne')
      simpa using this.map (algebraMap ℚ R)
    rw [coeff_one, ite_eq_right (by omega)]
    exact h.mul_right_eq_zero.mp (by rw [sub_mul, ← coeff_rescale, eq, one_mul, sub_self])

lemma constant_factor (v : R) : constantCoeff (factor v) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, factor, coeff_mk]
  simp

private lemma factor_rescale : rescale v (factor 1) = factor v := by
  apply PowerSeries.ext
  intro n
  simp [coeff_rescale, factor]

private lemma factor_mul_X : factor 1 * X = exp R - 1 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp
  | succ n => simp [coeff_succ_mul_X, factor, coeff_exp]

lemma factor_geo (v : R) (p : ℕ) :
    (∑ i ∈ range p, rescale v (exp R) ^ i) * factor v = p * rescale (p : R) (factor v) := by
  have base : (∑ i ∈ range p, exp R ^ i) * factor (1 : R) = p * rescale (p : R) (factor 1) := by
    apply mul_X_cancel
    rw [mul_assoc, factor_mul_X, geom_sum_mul, exp_pow_eq_rescale_exp,
      ← map_one (rescale (p : R)), ← map_sub, ← factor_mul_X, map_mul, rescale_X, map_natCast]
    ac_rfl
  simp_rw [← map_pow, ← map_sum, ← factor_rescale (v := v)]
  rw [← map_mul, base, map_mul, map_natCast, rescale_rescale, rescale_rescale, mul_comm (p : R)]

lemma normalize (hp : 1 < p) (n : ℕ) (v : Fin n → R) (m : R⟦X⟧)
    (init : constantCoeff m = 1)
    (eq : (∏ i, ∑ j ∈ range p, rescale (v i) (exp R) ^ j) * rescale (p : R) m = p ^ n * m) :
    m * ∏ i, factor (v i) = 1 := by
  refine invariant hp _ (by simp [constant_factor, init]) ?_
  have unit : IsUnit ((p : R⟦X⟧) ^ n) := by
    have : IsUnit (p : ℚ) := IsUnit.mk0 _ (by exact_mod_cast (show p ≠ 0 by omega))
    apply IsUnit.pow
    simpa using this.map (algebraMap ℚ R⟦X⟧)
  apply unit.mul_right_inj.mp
  rw [map_mul, map_prod, mul_left_comm]
  have : (p : R⟦X⟧) ^ n * ∏ i, rescale (p : R) (factor (v i)) =
      ∏ i, p * rescale (p : R) (factor (v i)) := by rw [prod_mul_distrib]; simp
  rw [this]
  simp_rw [← factor_geo]
  rw [prod_mul_distrib, ← mul_assoc, mul_comm (rescale _ _), eq, mul_assoc]

end OAI.NumberTheory.Langlands.AG.Todd
end
end

/-! Recording codimension as power series degree. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG.Todd

variable {C : Type 1} [Category.{1} C] [HasPullbacks C] [BM C] [Biv C] {X Y : C}

open PowerSeries

/-- Power series recording components of nonnegative weight. See `Positive`. -/
def record (a : A X) : PowerSeries (A X) := mk fun i ↦ a.part i

lemma coeff_record (a : A X) (i) : coeff i (record a) = a.part i := coeff_mk ..

/-- Cohomology spanned by nonnegative weights (induction formulation). -/
def Positive (X : C) : Prop :=
  ∀ (P : A X → Prop) (_homog : ∀ (i : ℕ) (a : A X), a.HasDegree i → P a)
    (_add : ∀ a b, P a → P b → P (a+b)), ∀ a, P a

variable [GradeLaw C]

lemma positive [Good X] {x : CH X} {n : ℤ} (hx : Duality x n)
    (bound : ∀ i > n, grade X i = ⊥) : Positive X := by
  intro P homog add a
  let f := Op.fromClass x (𝟙 X)
  have e : f (a.eval x) = a := hx.ext (hx.fromClass_eval ..)
  rw [← e]
  induction (a.eval x) using (GradeLaw.split X).inductionOn with
  | add _ _ ha hb => rw [map_add]; exact add _ _ ha hb
  | homog i b hb =>
    by_cases h : n < i
    · rw [bound _ h, Submodule.mem_bot] at hb
      subst b
      rw [map_zero]
      exact homog 0 _ ((Op.graded _ _).zero_mem)
    · apply homog (n - i).toNat
      rw [Int.toNat_of_nonneg (by omega)]
      exact hx.fromClass_degree _ hb

variable [HomogeneousSeeds C]

lemma record_deg {i : ℕ} {a : A X} (ha : a.HasDegree i) :
    record a = monomial i a := by
  apply ext
  intro j
  rw [coeff_record, coeff_monomial]
  split
  · subst j
    exact ha.part_self (.id _)
  · exact ha.part_zero (.id _) (by omega)

lemma record_add (a b : A X) : record (a + b) = record a + record b := by
  apply ext
  intro i
  rw [coeff_record, map_add, coeff_record, coeff_record, Op.part_add (.id _)]

lemma record_pull (f : X ⟶ Y) (b : A Y) :
    record (A.pull f b) = PowerSeries.map (A.pull f).toRingHom (record b) := by
  apply ext
  intro i
  rw [coeff_record, coeff_map, coeff_record]
  exact (b.part_base (.id _) _ _).symm

def recordHom (h : Positive X) : A X →+* PowerSeries (A X) where
  toFun := record
  map_zero' := by simpa using record_add (0 : A X) 0
  map_one' := by rw [record_deg (i := 0) (.one _), monomial_zero_eq_C_apply, map_one]
  map_add' := record_add
  map_mul' a b := by
    induction a using h with
    | _add _ _ ha hb => rw [add_mul, record_add, ha, hb, record_add, add_mul]
    | _homog i a ha =>
      induction b using h with
      | _add _ _ hc hd => rw [mul_add, record_add, hc, hd, record_add, mul_add]
      | _homog j b hb =>
        rw [record_deg ha, record_deg hb, monomial_mul_monomial]
        apply record_deg
        rw [Nat.cast_add]
        exact ha.mul hb

lemma Positive.part_neg (h : Positive X) {i : ℤ} (hi : i < 0) (a : A X) : a.part i = 0 := by
  induction a using h with
  | _homog _ _ ha => exact ha.part_zero (.id _) (by omega)
  | _add _ _ ha hb => rw [Op.part_add (.id _), ha, hb, add_zero]

lemma Positive.injective (h : Positive X) : Function.Injective (record (X := X)) := by
  intro a b e
  apply Op.part_ext (.id _)
  intro i
  by_cases hi : i < 0
  · rw [h.part_neg hi, h.part_neg hi]
  · rw [← Int.toNat_of_nonneg (show 0 ≤ i by omega), ← coeff_record, ← coeff_record, e]

end OAI.NumberTheory.Langlands.AG.Todd
