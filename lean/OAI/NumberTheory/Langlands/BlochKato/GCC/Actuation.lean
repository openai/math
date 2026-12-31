module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.FinMatch
public import OAI.NumberTheory.Langlands.FRep.HT

/-! # Curve representations of simple geometric coefficients — finite places -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open GlobalLanglandsGroup GaloisReciprocity

variable [PeriodRings] [LocalWDData]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {X : FRep (QpBar p) (AbsGal F)}

variable (K ι e X)

/-- Geometric weight (= negative arithmetic weight, on simple geometrics). -/
def geometricWeight : ℤ := ⌊-X.arithWeight⌋

/-- Centered WD pair. -/
def localWd (v : FinPlace F) : WD ℂ (LocalWeil v.Comp) :=
  ((X.wd v).map ι.toRingHom).twist ((geometricWeight X : ℂ) / 2)

/-- Centered parameter (orientation: uses X itself, not the dual). -/
def localType (v : FinPlace F) : Param (LocalWeil v.Comp × SU2) :=
  (localWd ι X v).toParam

/-- Normalized curve coefficient. -/
def response : Param (ZF K e) :=
  ((aut K e ι X).comp (ContinuousMonoidHom.inr ..)).comp (ContinuousMonoidHom.snd ..)

/-- Finite matching conclusions. -/
structure Audition : Prop where
  weight : (geometricWeight X : ℚ) = -X.arithWeight
  rep : (response K ι e X).rep.Iso
    (((aut K e ι X).rep.comp (MonoidHom.inr ..)).comp (MonoidHom.snd ..))
  loc (v : FinPlace F) : (response K ι e X).locFin v = localType ι X v
  wd (v : FinPlace F) : (localWd ι X v).cl = (localType ι X v).wd

def Actuation : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {X : FRep (QpBar p) (AbsGal F)},
    X.Geometric → X.Simple → Audition K ι e X

end OAI.NumberTheory.Langlands.BlochKato.GCC

