module

public import OAI.NumberTheory.Langlands.LocalWeil.UpperRam
public import OAI.NumberTheory.Langlands.BlochKato.CentralParam
public import OAI.NumberTheory.Langlands.Param.Family
public import OAI.NumberTheory.Langlands.ParamFamily.Euler
public import OAI.NumberTheory.Langlands.NormalizationAPI

/-!
# Central Euler law
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato
open GlobalLanglandsGroup

variable [PeriodRings] [LocalWDData]
    (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]

/-- Orders of the two dual parameters at the spectral center. -/
class CentralLaw : Prop where
  ord {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} {X : FRep (QpBar p) (AbsGal F)} :
    X.Geometric → X.HasWeight ι (-1) →
      ∀ A, A = centralParam K e ι X ∨ A = (centralParam K e ι X).dual →
        A.locFamily.euler.L.ord (1/2) = X.ordL ι ∅

end OAI.NumberTheory.Langlands.BlochKato
