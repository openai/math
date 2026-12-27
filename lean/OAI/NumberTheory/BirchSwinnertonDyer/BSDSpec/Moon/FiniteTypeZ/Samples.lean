module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Point
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FinitePoints

/-!
# Finiteness of finite-field points
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon

open AlgebraicGeometry CategoryTheory BSD.Common

public lemma FiniteTypeZ.finite (X : Scheme.{0}) [FiniteTypeZ X]
    (F : Type) [Field F] [Finite F] : Finite (Spec (.of F) ⟶ X) := by
  let Y := Over.mk (specZIsTerminal.from X)
  have : LocallyOfFiniteType Y.hom := loc (X := X)
  have : QuasiCompact Y.hom := qc (X := X)
  have := finite_over_hom (Int.castRingHom F) Y
  exact Finite.of_injective
    (fun f => (Over.homMk f (specZIsTerminal.hom_ext _ _) :
      spOver (Int.castRingHom F) ⟶ Y))
    (fun _ _ h => congrArg (·.left) h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon
