module

public import OAI.NumberTheory.Langlands.BlochKato.Price.InflateAPI
public import OAI.NumberTheory.Langlands.BlochKato.Price.SpaceAPI
import OAI.NumberTheory.Langlands.BlochKato.Price.CounterMain
import OAI.NumberTheory.Langlands.BlochKato.Price.HomeClosure
import OAI.NumberTheory.Langlands.BlochKato.Price.GlueClosure
import OAI.NumberTheory.Langlands.BlochKato.Price.Point
import OAI.NumberTheory.Langlands.BlochKato.Price.ToPhase
import OAI.NumberTheory.Langlands.BlochKato.Price.SpaceJoin

/-!
# Space operations (closure)
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

attribute [local instance]
  dualityAPI homeAPI glueAPI

theorem inflateAPI : InflateAPI := by
  exact deriveInflate

theorem phaseAPI : PhaseAPI := by
  let := inflateAPI
  exact derivePhase

theorem spaceAPI : SpaceAPI := by
  let := phaseAPI
  let := deriveDuplicate
  exact space_of_phase

end OAI.NumberTheory.Langlands.BlochKato.Price
