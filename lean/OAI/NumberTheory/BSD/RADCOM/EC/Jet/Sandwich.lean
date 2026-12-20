module
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.SandwichSpec
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Rows

namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

public class SandwichThm : Prop where
  spec (E : Curve) : SandwichSpec E.adapt

end OAI.NumberTheory.BSD.RADCOM.C04.Raster
