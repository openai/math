module

public import OAI.ArithmeticGeometry.Langlands.Avatar.Balance
import OAI.NumberTheory.Langlands.HeckeChar.GlobalUnitary

public section

namespace OAI.ArithmeticGeometry.Langlands.Avatar

open NumberTheory.Langlands

theorem exponentLaw : ExponentLaw where
  localExponent := HeckeChar.exponent_localComponent

/-- Global rank-one theorem via class field theory. -/
theorem step [PeriodRings] [LocalWDData] [GeoAPI]
    [LocalReciprocity] [GlobalReciprocity] [LocalAvatar] : AvatarAPI :=
  letI := exponentLaw
  api

end OAI.ArithmeticGeometry.Langlands.Avatar
