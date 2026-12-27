module
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.SeriesImpl.SeriesImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Parts

/-!
Accessor for packed series.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool

theorem series_eq (C : Context) : series C = SeriesImpl.bundle C := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
