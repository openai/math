module

public import OAI.NumberTheory.Langlands.AbelSb

/-!
# Exact chains

Finite exact sequences can be represented as chains indexed by `ℕ`, padded with zeros on
the right. `ExactChain d` means that the sequence, preceded by zero, is exact.
`ExactMod d U` means that `d` induces such an exact sequence on the quotients by `U`.
Similarly `ExactOn d U` tests exactness on the subobjects `U`.

Application to Koszul tests: P4 §91.
-/

@[expose] public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

variable {C : Ac} [Abel C] {X : ℕ → C}

/-- The chain, preceded by zero, is exact. -/
structure ExactChain (d : ∀ i, Mor (X i) (X (i + 1))) : Prop where
  monic : (d 0).Monic
  exact (i : ℕ) : ExactA (d i) (d (i + 1))

/-- The arrows `d` induce an exact chain on the quotients by `U`. -/
structure ExactMod (d : ∀ i, Mor (X i) (X (i + 1))) (U : ∀ i, Sb (X i)) : Prop where
  zero : (d 0).pull (U 1) = U 0
  succ (i : ℕ) : (d (i + 1)).pull (U (i + 2)) = (d i).range ⊔ U (i + 1)

/-- The arrows `d` induce an exact chain on `U`. -/
structure ExactOn (d : ∀ i, Mor (X i) (X (i + 1))) (U : ∀ i, Sb (X i)) : Prop where
  zero : (d 0).ker ⊓ U 0 = ⊥
  succ (i : ℕ) : (d (i + 1)).ker ⊓ U (i + 1) = (d i).push (U i)

end OAI.CategoryTheory.Langlands
