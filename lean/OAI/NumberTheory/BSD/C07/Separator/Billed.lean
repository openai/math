module

public import OAI.NumberTheory.BSD.C07.Trial.Dial
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Fee
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Currency
public import OAI.NumberTheory.BSD.C14.Dual.Basic
public import OAI.NumberTheory.BSD.C07.Separator.Bill
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial
open MeasureTheory BSD.Separator

variable {A : AC}

/-- Trial hits with mean cost bound. The price is per rank, averaged over
a threshold interval; `Bill` permits a measurable majorant. -/
def Billed (K : ℝ) (B : Box) (S : A.Bundle) (d : Dial) (hit : ℝ → Sig → S.DCut) : Prop :=
  ∀ {X D : ℝ}, d.Good B X → 0 < D → D ≤ X → ∀ k : Sig,
    Bill (volume.restrict (Set.Ioo (X-D) X))
      (fun e ↦ (S.cost (hit e k)).toENNReal)
      (ENNReal.ofReal (D * S.rank * K * singleFee B d.a d.c D))

end OAI.NumberTheory.BSD.C07.Trial
