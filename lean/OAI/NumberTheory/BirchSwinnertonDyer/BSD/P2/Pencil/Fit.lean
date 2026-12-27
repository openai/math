module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PencilDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Geo

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

/-- Same as `Pencil.IsGeom`, to reduce build dependencies. See `Pencil.fit_iff`. -/
noncomputable def Fit (P : Pencil) : Prop := by
  exact P.IsGeom

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
