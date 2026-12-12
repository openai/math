module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Spec
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.HeightProfile
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Obstruction
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.TensorHeight

/-!
# Height input (unconditional)

Apply the height obstruction to obtain a cold price satisfying the height inequality.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open OAI.NumberTheory.Transcendence.Schanuel

public theorem exists_price : HeightInput := by
  intro K _ h
  obtain ⟨H, ho, ht⟩ := exists_of_heightObstruction heightObstruction K h
  exact ⟨H, archOnly_height ho, ht⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
