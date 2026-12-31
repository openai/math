module

public import OAI.NumberTheory.Langlands.AG.QC.Sec
public import OAI.NumberTheory.Langlands.AG.QC.BaseChange
public import OAI.NumberTheory.Langlands.ED.Curve

/-!
# Base change of sections on the elliptic curve
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open AG QC ED

variable [Curve] (k : Type) [Field k] [Algebra K0 k]

def BasisBC : Prop :=
  ∀ (M : QC E) (ι : Type) (b : Module.Basis ι K0 M.Sec),
    ∃ b' : Module.Basis ι k ((QC.baseChange (algebraMap K0 k)).obj M).Sec,
      ∀ {R : CommAlgCat.{0} k} (x : E.baseChange (algebraMap K0 k) R) (i),
        (b' i).eval x = (b i).eval x

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
