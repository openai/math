module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Gauge extension tool

To choose scalar coordinates on all lines at one point, in a way
compatible with addition of lines and normalized for all trivialized
lines, we need extension of a homomorphism to scalars from a subgroup.
This is an application of injectivity of divisible abelian groups.
-/

namespace OAI.NumberTheory.BSD.AG

variable {G K : Type*} [AddCommGroup G] [Field K] [IsAlgClosed K]

public theorem extend_character (S : AddSubgroup G)
    (χ : S →+ Additive (Kˣ)) : ∃ ψ : G →+ Additive (Kˣ), ψ.comp S.subtype = χ := by
  have : ∀ {n : ℕ}, n ≠ 0 →
      Function.Surjective (fun a : Additive (Kˣ) => n • a) := by
    intro n hn x
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul.val) (Nat.pos_of_ne_zero hn)
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact x.toMul.ne_zero (hy.symm.trans (zero_pow hn))
    refine ⟨Additive.ofMul (Units.mk0 y hy0), ?_⟩
    apply Additive.toMul.injective
    apply Units.ext
    exact hy
  let : DivisibleBy (Additive Kˣ) ℕ := divisibleByOfSMulRightSurj _ _ this
  let : DivisibleBy (Additive Kˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  exact (Module.Baer.of_divisible (Additive Kˣ)).extension_property_addMonoidHom
    S.subtype S.subtype_injective χ

end OAI.NumberTheory.BSD.AG
