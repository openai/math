module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Label
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Satake

/-! # The normalized comparison is a cover with this representation property -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]
variable {K G : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Group G] [TopologicalSpace G] [GalCompact G]
variable {F : Type} [Field F] [NumberField F]

open GlobalLanglandsGroup
variable [HasLoc K]

variable (K) in
/-- T_V from the manuscript. Restricting the raw parameter to the compact
group removes the norm twist. No dualization of X here (P8 geometric
direction). -/
def curveType (ι : QpBar p ≃+* ℂ) (e : ClosureHom ℚ F)
    (X : FRep (QpBar p) (AbsGal F)) : FRep ℂ (KF K e) :=
  (_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.aut K e ι X).rep.comp (MonoidHom.inr _ _)

def Corresponds [PeriodRings] (ι : QpBar p ≃+* ℂ) (A : Label p G)
    (c : Cover K G) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    (X : FRep (QpBar p) (AbsGal F)),
    X.Geometric → X.Semisimple →
    ((A.row e X).comp (c.map e).toMonoidHom).Iso (curveType K ι e X)
