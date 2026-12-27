module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RealizationBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Heavy


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

public def IsWorld : Realization → Prop := by
  exact HeavyWorld

public class World (R : Realization) : Prop where
  property : R.IsWorld

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
