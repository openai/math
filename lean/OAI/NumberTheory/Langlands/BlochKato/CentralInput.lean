module

public import OAI.NumberTheory.Langlands.BlochKato.Harmonic
public import OAI.NumberTheory.Langlands.HilbRep.HarmonicAverage
public import OAI.NumberTheory.Langlands.HilbRep.Representation
public import OAI.NumberTheory.Langlands.BlochKato.CentralParam

/-!
# Harmonic comparison input
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato
open GlobalLanglandsGroup

variable [PeriodRings] [LocalWDData]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    (H : HilbRep (TimeGroup K))

/-- Harmonic comparison for all weight −1 geometric representations,
as needed for the Artin-twisted comparison. -/
class CentralInput : Prop where
  harmonic {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} {X : FRep (QpBar p) (AbsGal F)} :
    X.Geometric → X.HasWeight ι (-1) →
      HarmonicInput (ZF.gal K e).toMonoidHom (H.resTime (KF K e)).rep
        X ι (centralParam K e ι X).rep

end OAI.NumberTheory.Langlands.BlochKato
