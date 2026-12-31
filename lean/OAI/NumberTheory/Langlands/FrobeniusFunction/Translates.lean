module

public import OAI.NumberTheory.Langlands.TranslatesDefs
public import OAI.NumberTheory.Langlands.FRep.GeoGlobal

/-!
# Frobenius class functions with finite translate dimension

P7 class-height and incidence.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {F k : Type} [Field F] [NumberField F] [Field k] [TopologicalSpace k]

/-- A continuous, central, finite-translate-dimensional class function,
unramified outside finitely many places. -/
structure FrobeniusFunction (f : AbsGal F → k) : Prop where
  continuous : Continuous f
  central : ∀ x y, f (x * y) = f (y * x)
  finite : FiniteTranslates f
  finitelyRamified : (translateRep finite).FinitelyRamified

end OAI.NumberTheory.Langlands
