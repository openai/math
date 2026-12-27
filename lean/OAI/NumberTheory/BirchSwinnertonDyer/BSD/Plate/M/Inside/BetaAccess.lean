module
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BQCup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.Full

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside

public theorem beta_right {X Y} (f : model.hom X Y) (Z) (y z) :
    model.pull (model.right Z f) (Y.bqCross Z y z) = X.bqCross Z (model.pull f y) z := by
  exact Stable.full.beta f Z y z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside
