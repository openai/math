module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ScalarBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.NullUpper

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-- The controlled null ceiling, by the padding construction. -/
public noncomputable def Seam.ceiling : NullCeiling Seam where
  roof := Seam.nullUpper
  le := Seam.le_nullUpper
  nonneg := Seam.nullUpper_nonneg
  null := Seam.nullUpper_nulls
  zero := Seam.nullUpper_zero
  rev_roof s := (Seam.nullUpper_rev s).symm
  controlled hp := hp.nullUpper

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
