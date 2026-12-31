module

public import OAI.NumberTheory.Langlands.AcBasic

/-!
# Equivalence of additive categories
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {D : Ac}

/-- Property of being an equivalence. -/
structure AF.IsEquiv (F : AF C D) : Prop where
  full : F.Full
  faithful : F.Faithful
  essSurj : F.EssSurj

/-- Equivalence with inverse data satisfying the triangle identity. -/
structure EquivA (C : Ac) (D : Ac) where
  functor : AF C D
  inverse : AF D C
  unit : AI (AF.id C) (functor.seq inverse)
  counit : AI (inverse.seq functor) (AF.id D)
  triangle : ∀ X, functor.map (unit.app X).hom = (counit.app (functor X)).inv

end OAI.NumberTheory.Langlands
