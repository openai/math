module

public import OAI.NumberTheory.Langlands.LineExpr
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineExpr.LineMono

/-! The ordinary algebraic resolution: no extra lines -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem dryProof [LineResolutionAPI] : ResolutionAPI false where
  valid M _ := by
    apply M.res_valid_of_exists
    obtain ⟨H,h⟩ := LineResolutionAPI.exists_valid M (ι := Empty) 0
    refine ⟨H.toResolution,h.full,⟨h.generates.generic, ?_⟩,by simp,h.realize_cut,h.cutExact⟩
    intro _ L
    obtain ⟨X,e,he⟩ := h.generates.forms L
    rw [show H.line = 0 from Subsingleton.elim .., LineExpr.eval_zero] at he
    exact ⟨X,he⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
