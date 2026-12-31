module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Height one via projection
-/

@[expose] public section
noncomputable section

namespace OAI.Algebra.Langlands.Resultant

open scoped Polynomial nonZeroDivisors

attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
private theorem height_poly {R : Type} [CommRing R] [IsDomain R]
    (p : Ideal R[X]) [p.IsPrime] (h : ∀ r, Polynomial.C r ∈ p → r = 0) :
    p.height ≤ 1 := by
  have hd : Disjoint (R⁰.map Polynomial.C : Set R[X]) p := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨r,hr,rfl⟩ hp
    exact nonZeroDivisors.ne_zero hr (h r hp)
  rw [← IsLocalization.height_map_of_disjoint (S := (FractionRing R)[X]) _ p hd]
  have w := Ideal.height_le_ringKrullDim_of_ne_top
    (IsLocalization.isPrime_of_isPrime_disjoint _ (FractionRing R)[X] p inferInstance hd).ne_top
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add] at w
  exact WithBot.coe_le_coe.mp w

open MvPolynomial

theorem principal_projection {α k : Type} [Field k] (i : α)
    (p : Ideal (MvPolynomial α k)) [p.IsPrime] (hne : p ≠ ⊥)
    (h : ∀ f ∈ p, degreeOf i f = 0 → f = 0) : p.IsPrincipal := by
  classical
  apply UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
  apply le_antisymm
  · let e := ((renameEquiv k (Equiv.optionSubtypeNe i).symm).trans
      (optionEquivLeft k _)).toRingEquiv
    rw [← e.symm.height_comap p]
    refine height_poly _ fun r hr => ?_
    have hh := h _ (Ideal.mem_comap.mp hr) (by
      rw [degreeOf_eq_natDegree i]
      change (e (e.symm _)).natDegree = 0
      simp)
    simpa using hh
  · simpa using Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hne)

end OAI.Algebra.Langlands.Resultant
