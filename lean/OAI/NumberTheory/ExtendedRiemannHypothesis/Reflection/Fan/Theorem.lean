module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Splitting
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Compose
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Binary

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

/-- Integer splitting theorem. -/
public theorem splitting : SplittingThm := by
  intro K _ _
  obtain ⟨C, h⟩ := binary K
  exact ⟨max 10000 C, fun Q hQ =>
    splitting_of_binary (max_le_iff.mp hQ).1 (h Q (max_le_iff.mp hQ).2)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
