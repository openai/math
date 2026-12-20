module

public import OAI.AlgebraicGeometry.Resolution.Graded.Cox.Dot
public import OAI.RingTheory.LogValuation.Basic

/-!
# Evaluating Laurent monomials
-/

open OAI.RingTheory

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Graded

variable {I J K : Type*} [Fintype I] [Field K]

open Cox

/-- A Laurent monomial. -/
def laurentMonomial (z : I → K) (a : I → ℤ) : K := ∏ i, z i ^ a i

lemma laurentMonomial_ne_zero {z : I → K} (hz : ∀ i, z i ≠ 0) (a : I → ℤ) :
    laurentMonomial z a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hz i)

lemma laurentMonomial_zero (z : I → K) : laurentMonomial z 0 = 1 := by simp [laurentMonomial]

lemma laurentMonomial_add {z : I → K} (hz : ∀ i, z i ≠ 0) (a b : I → ℤ) :
    laurentMonomial z (a + b) = laurentMonomial z a * laurentMonomial z b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add₀ (hz _), Finset.prod_mul_distrib]

lemma laurentMonomial_sub {z : I → K} (hz : ∀ i, z i ≠ 0) (a b : I → ℤ) :
    laurentMonomial z (a - b) = laurentMonomial z a / laurentMonomial z b := by
  rw [eq_div_iff (laurentMonomial_ne_zero hz _), ← laurentMonomial_add hz, sub_add_cancel]

lemma laurentMonomial_smul (z : I → K) (m : ℤ) (a : I → ℤ) :
    laurentMonomial z (m • a) = (laurentMonomial z a) ^ m := by
  simp [laurentMonomial, zpow_mul', Finset.prod_zpow]

lemma laurentMonomial_unit (z : I → K) (i : I) : laurentMonomial z (unit i) = z i := by
  classical
  simp [laurentMonomial, unit_apply, pow_ite]

lemma laurentMonomial_sum {z : I → K} (hz : ∀ i, z i ≠ 0) (s : Finset J) (a : J → I → ℤ) :
    laurentMonomial z (∑ j ∈ s, a j) = ∏ j ∈ s, laurentMonomial z (a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laurentMonomial_zero]
  | insert j s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, laurentMonomial_add hz, ih]

lemma laurentMonomial_dot [Fintype J] {z : I → K} (hz : ∀ i, z i ≠ 0) (a : J → ℤ)
    (b : J → I → ℤ) :
    laurentMonomial z (dot a b) = laurentMonomial (fun j => laurentMonomial z (b j)) a := by
  rw [dot, laurentMonomial_sum hz]
  exact Finset.prod_congr rfl fun _ _ => laurentMonomial_smul ..

lemma map_laurentMonomial {L F : Type*} [Field L] [FunLike F K L] [MonoidWithZeroHomClass F K L]
    (f : F) (z : I → K) (a : I → ℤ) :
    f (laurentMonomial z a) = laurentMonomial (fun i => f (z i)) a := by simp [laurentMonomial]

/-- A log valuation converts the value of a Laurent monomial into a linear
combination of the coordinate values. -/
lemma value_laurentMonomial {Γ : Type*}
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (v : LogValuation K Γ) {z : I → K} (hz : ∀ i, z i ≠ 0) (a : I → ℤ) :
    v.value (laurentMonomial z a) = dot a (fun i => v.value (z i)) := by
  apply v.value_eq
  rw [laurentMonomial, v.map_prod, dot, ← WithBot.coe_addHom, map_sum, WithBot.coe_addHom]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [v.eq_value (zpow_ne_zero _ (hz i)), v.value_zpow]

end OAI.AlgebraicGeometry.Resolution.Graded
