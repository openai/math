module

public import OAI.NumberTheory.Langlands.NormalizationAPI
public import OAI.NumberTheory.Langlands.FRep.Chi
public import OAI.NumberTheory.Langlands.FRep.Extension

/-!
# Order formula statements

This file specifies Paper 9's main scalar formulas and their inequalities.
Definitions use `[PeriodRings]` and `[LocalWDData]`; final theorems must use the canonical
construction. For API clarity we separate:
* the numerical statements (here; with totalizations `finrank` and `ordL`),
* well-definedness: finite-dimensionality and meromorphic continuation,
* `geomExt` equals `selmer ∅` in central weight, with `geomExt` identifying
  the geometric extensions.

Together these statements express the results as in the manuscript.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato

variable [PeriodRings] [LocalWDData]

/-- Upper bound for central extension classes over ℚ (`sr:upper`). -/
def UpperRat : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {V : FRep (QpBar p) (AbsGal ℚ)}
    {ι : QpBar p ≃+* ℂ},
    V.Geometric → V.Simple → V.HasWeight ι (-1) →
    ∀ {m : ℕ} (c : Fin m → V.Z1),
      (∀ i, (c i).extension.Geometric) →
      LinearIndependent (QpBar p) (V.mkH1 ∘ c) →
      (m : ℤ) ≤ V.ordL ι ∅

/-- Lower bound for central Selmer groups over ℚ (`th:AR`). -/
def LowerRat : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {V : FRep (QpBar p) (AbsGal ℚ)}
    {ι : QpBar p ≃+* ℂ},
    V.Geometric → V.Simple → V.HasWeight ι (-1) →
    V.ordL ι ∅ ≤ (V.hSelmer ∅ : ℤ)

/-- Central order (in)equality. -/
def CentralWith (R : ℤ → ℤ → Prop) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {V : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ},
    V.Geometric → V.HasWeight ι (-1) →
    R (V.hSelmer ∅) (V.ordL ι ∅)

/-- General order (in)equality. -/
def AllOrdersWith (R : ℤ → ℤ → Prop) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)},
    X.Geometric →
    ∀ (ι : QpBar p ≃+* ℂ) (T : Finset (FinPlace F)),
      R (X.selmerChi T) (X.dagger.ordL ι T)

/-- Central order formula (`bk:central` except Ext = Selmer). -/
def Central : Prop := CentralWith Eq

/-- Order formula (`bk:mixed`). -/
def AllOrders : Prop := AllOrdersWith Eq

end OAI.NumberTheory.Langlands.BlochKato
