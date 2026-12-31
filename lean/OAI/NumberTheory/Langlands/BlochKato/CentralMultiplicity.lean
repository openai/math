module

public import OAI.NumberTheory.Langlands.BlochKato.CentralParam
public import OAI.NumberTheory.Langlands.NormalizationAPI
public import OAI.NumberTheory.Langlands.CompactURep
public import OAI.NumberTheory.Langlands.HilbRep.HarmonicAverage
public import OAI.NumberTheory.Langlands.HilbRep.Representation

/-!
# Harmonic multiplicity API
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato
open GlobalLanglandsGroup

variable [PeriodRings] [LocalWDData]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    (H : HilbRep (TimeGroup K))

class CentralMultiplicity : Prop where
  mult {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} {X : FRep (QpBar p) (AbsGal F)} :
    X.Geometric → X.HasWeight ι (-1) →
      ∀ (R : FRep ℂ (ZF K e)), R.UNITARY →
        (R.char = (centralParam K e ι X).char ∨ R.char = (centralParam K e ι X).dual.char) →
        let M := R.ρ.IntertwiningMap (H.resTime (KF K e)).rep
        FiniteDimensional ℂ M ∧ (Module.finrank ℂ M : ℤ) = X.ordL ι ∅

end OAI.NumberTheory.Langlands.BlochKato
