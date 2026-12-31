module

public import OAI.NumberTheory.Langlands.TangentAPI
import OAI.NumberTheory.Langlands.Resid.TangentProof

/-! Closing the tangent API. -/

public section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

theorem tangentAPI : TangentAPI := by
  exact ⟨Resid.logarithm_good⟩

end OAI.ArithmeticGeometry.Langlands
