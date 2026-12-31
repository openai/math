module

public import OAI.NumberTheory.Langlands.FRep.Weights
public import OAI.NumberTheory.Langlands.FRep.FRepSubquot
public import OAI.NumberTheory.Langlands.SubrepLattice

/-!
# The weight filtration

Total definitions. The defining property (`HasWeightFiltration`)
is asserted later on geometric coefficients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open Filter

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  (X : FRep (QpBar p) (AbsGal F)) (ι : QpBar p ≃+* ℂ)

/-- Weight filtration step. -/
def weightFil (j : ℤ) : X.Subrep :=
  sSup {S | (X.sub S).WeightsIn ι (Set.Iic j)}

/-- Weight graded piece. -/
def weightGr (j : ℤ) : FRep (QpBar p) (AbsGal F) :=
  X.subquot (X.weightFil ι j) (X.weightFil ι (j - 1))

/-- A weight cut at j has subobject weights ≤ j and quotient weights > j. -/
structure IsWeightCut (j : ℤ) (S : X.Subrep) : Prop where
  low : (X.sub S).WeightsIn ι (Set.Iic j)
  high : (X.quot S).WeightsIn ι (Set.Ioi j)

structure HasWeightFiltration : Prop where
  cut (j : ℤ) : X.IsWeightCut ι j (X.weightFil ι j)
  lower : ∀ᶠ j in atBot, X.weightFil ι j = ⊥
  upper : ∀ᶠ j in atTop, X.weightFil ι j = ⊤

lemma weightFil_mono : Monotone (X.weightFil ι) :=
  fun _ _ h => sSup_le_sSup (fun _ hS =>
    WeightsIn.mono hS (Set.Iic_subset_Iic.mpr h))

end OAI.NumberTheory.Langlands.FRep
