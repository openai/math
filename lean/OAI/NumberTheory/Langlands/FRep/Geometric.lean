module

public import OAI.NumberTheory.Langlands.FRep.LocalGeometric.Local
public import OAI.NumberTheory.Langlands.FRep.GeoGlobal

/-!
# Geometric Galois representations over number fields
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

variable {F : Type} [Field F] [NumberField F] [PeriodRings] {p : ℕ} [Fact p.Prime]

/-- Geometric: continuous, unramified outside finitely many places, de Rham above p. -/
structure Geometric (X : FRep (QpBar p) (AbsGal F)) : Prop where
  isContinuous : X.IsContinuous
  finitelyRamified : X.FinitelyRamified
  loc (v : FinPlace F) : (X.loc v).LocalGeometric

end OAI.NumberTheory.Langlands.FRep
