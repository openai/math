module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Instance
public import OAI.NumberTheory.Langlands.ED.Origin
public import OAI.NumberTheory.Langlands.AG.QC.Line.BaseChange

/-!
# Canonical twice-origin line
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open AG ED

variable [Curve] [OriginData] (k : Type) [Field k] [Algebra K0 k]

scoped instance originTheta : Theta k := ⟨(theta.mul theta).baseChange (algebraMap K0 k)⟩

lemma L2_def : L2 k = (theta.mul theta).baseChange (algebraMap K0 k) := rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
