module

public import OAI.NumberTheory.Langlands.RankedDegree
public import OAI.NumberTheory.Langlands.Score.Score
public import OAI.NumberTheory.Langlands.ERealDefs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Lovász extension of a degree (definitions)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Degree

open MeasureTheory

variable {L : Type*} [CompleteLattice L] [Ranked L]

/-- Lovász integrand at level t. -/
def layer (D : Degree L) (F : Score L) (t : ℝ) : EReal :=
  D (F.ge t) - if t ≤ 0 then D ⊤ else 0

/-- Lovász extension of the degree to scores, in total units (P1). -/
def lovasz (D : Degree L) (F : Score L) : EReal :=
  eIntegral volume (D.layer F)

/-- Neutral degree (all slopes zero). -/
def Neutral (D : Degree L) : Prop :=
  (∀ x, D x ≤ 0) ∧ D ⊤ = 0

end OAI.NumberTheory.Langlands.Degree
