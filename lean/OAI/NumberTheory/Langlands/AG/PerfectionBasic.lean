module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Frobenius including on the zero ring

The `ZeroCast` class conveniently expresses that the characteristic divides
a given natural number. In particular this encompasses all test algebras
over a field of characteristic `p`, not just the nontrivial ones.

We provide the Frobenius endomorphism and, in the perfect case, automorphism
in this generality, definitionally compatible with Mathlib's.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG

/-- The characteristic divides `p`. -/
class ZeroCast (R : Type*) [AddMonoidWithOne R] (p : ℕ) : Prop where
  eq_zero (R p) : (p : R) = 0

namespace ZeroCast

instance (priority := low) of_charP (R : Type*) [AddMonoidWithOne R] (p : ℕ) [CharP R p] :
    ZeroCast R p := ⟨CharP.cast_eq_zero R p⟩

variable {R S : Type*} [CommSemiring R] [CommSemiring S] (p : ℕ) [ZeroCast R p]

theorem map (f : R →+* S) : ZeroCast S p :=
  ⟨by rw [← map_natCast f p, eq_zero, map_zero]⟩

theorem algebra (R S : Type*) [CommSemiring R] [CommSemiring S] (p : ℕ)
    [ZeroCast R p] [Algebra R S] : ZeroCast S p := map p (algebraMap R S)

variable (R) in
theorem charP [Nontrivial R] [Fact p.Prime] : CharP R p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).mpr (eq_zero R p)

end ZeroCast

instance commAlg_zeroCast {k : Type*} [CommRing k] (p : ℕ) [ZeroCast k p] (A : CommAlgCat k) :
    ZeroCast A p := ZeroCast.algebra k A p

variable (R : Type*) [CommSemiring R] (p : ℕ) [Fact p.Prime] [ZeroCast R p]

/-- Frobenius, including on the zero ring. -/
def pfrob : R →+* R where
  toFun x := x ^ p
  map_one' := one_pow _
  map_mul' _ _ := mul_pow _ _ _
  map_zero' := zero_pow (Fact.out : p.Prime).ne_zero
  map_add' x y := by
    cases subsingleton_or_nontrivial R
    · exact Subsingleton.elim ..
    · have := ZeroCast.charP R p
      exact add_pow_char x y p

theorem pfrob_apply (x : R) : pfrob R p x = x ^ p := rfl

variable [PerfectRing R p]

/-- Frobenius as an automorphism. -/
noncomputable def pfrobEquiv : R ≃+* R :=
  RingEquiv.ofBijective (pfrob R p) PerfectRing.bijective_frobenius

@[simp]
theorem coe_pfrobEquiv : ⇑(pfrobEquiv R p) = pfrob R p := rfl

@[simp]
theorem pfrob_pfrobEquiv_symm (x : R) :
    pfrob R p ((pfrobEquiv R p).symm x) = x :=
  (pfrobEquiv R p).apply_symm_apply x

@[simp]
theorem pfrobEquiv_symm_pfrob (x : R) :
    (pfrobEquiv R p).symm (pfrob R p x) = x :=
  (pfrobEquiv R p).symm_apply_apply x

end OAI.NumberTheory.Langlands.AG
