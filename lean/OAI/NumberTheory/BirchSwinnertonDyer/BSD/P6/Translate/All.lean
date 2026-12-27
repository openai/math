module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Certificate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Triangle


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate

public theorem certificate (X : Stage) : Nonempty X.Certificate := by
  exact achieved X

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate
