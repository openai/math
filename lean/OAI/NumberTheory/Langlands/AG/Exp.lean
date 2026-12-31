module

public import OAI.NumberTheory.Langlands.AG.ChargeRRAPI.ChargeRR
public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.WPerfBundle
public import OAI.NumberTheory.Langlands.AG.Homogeneous

/-!
# Exponential of the first Chern class
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [ChowCharge k]

/-- Chern character operation of a line. -/
def lineCharge {X : Space k} (L : QC.Line X) : A X :=
  charge (𝟙 X) _ (WK.bundle L.bund)

variable (k) [Orientation k] [ChowModelAPI k]

class LineChargeAPI : Prop where
  lineCharge_part {X : Space k} (L : QC.Line X) (n : ℕ) :
    (lineCharge L).part n = (n.factorial : ℚ)⁻¹ • (c1 L)^n
  rr_line {X : Space k} [QP X] (L : QC.Line X) :
    G.rr X (G.cl _ L.sheaf) = (lineCharge L).eval (rrClass X)

export LineChargeAPI (lineCharge_part rr_line)

end OAI.NumberTheory.Langlands.AG
