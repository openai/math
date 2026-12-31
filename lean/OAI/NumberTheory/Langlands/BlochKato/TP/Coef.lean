module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Basic.Finite.Defs

/-!
# Finite abelian coefficients used in the P9 TP interfaces

Morphisms use additive homs.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

structure Coef where
  carrier : Type
  [grp : AddCommGroup carrier]
  [finite : Finite carrier]

attribute [instance] Coef.grp Coef.finite
instance : CoeSort Coef Type := ⟨Coef.carrier⟩

abbrev Coef.of (A : Type) [AddCommGroup A] [Finite A] : Coef := ⟨A⟩

end OAI.NumberTheory.Langlands.BlochKato.TP

