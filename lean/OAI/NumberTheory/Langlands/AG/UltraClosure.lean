module

public import OAI.NumberTheory.Langlands.AG.UltraCharted
import OAI.NumberTheory.Langlands.AG.UltraProof
import OAI.NumberTheory.Langlands.AG.ChartedClosure

/-! # Ultra chart lemma closure -/

public section

namespace OAI.NumberTheory.Langlands.AG

theorem ultraChartedTheorem (k : Type) [Field k] : UltraCharted k := by
  let := chartedAPI k
  exact ultraCharted k

end OAI.NumberTheory.Langlands.AG
