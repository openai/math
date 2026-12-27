module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Actual
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Vertical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Vertical

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP

theorem vertical_accessor {R : Type} [CommRing R] (X : QP R) :
    X.vertical = Actual.packModel X := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP
