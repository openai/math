module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Model
public import OAI.NumberTheory.Langlands.BlochKato.TP.WingBounds
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.Weights
public import OAI.NumberTheory.Langlands.FRep.Chi
public import OAI.NumberTheory.Langlands.FRep.DPlus

/-!
# Scale the Selmer group using a model
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

/-- If we have one geometric representation of weight -1 and
its Qp model by restriction of scalars (no hypotheses on other
embeddings), we get the exact Selmer and archimedean dimensions
together with the needed negative-weight properties. -/
def ScaleSelmer [PeriodRings] : Prop :=
  ∀ {p : ℕ} [Fact p.Prime]
    {V : FRep (QpBar p) (AbsGal ℚ)} {X : FRep ℚ_[p] (AbsGal ℚ)}
    {f : ℕ} {ι : QpBar p ≃+* ℂ},
    V.Geometric → V.HasWeight ι (-1) → Model V X f →
    Flutters X ∧ altitude X = f * V.hSelmer ∅ ∧ TP.dPlus X = f * V.dPlus
