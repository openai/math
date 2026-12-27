module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Line
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Fit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GeoExists
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.FitGeo

namespace OAI.NumberTheory.BirchSwinnertonDyer

public theorem BSD.P2.Pencil.line_fit : BSD.P2.Pencil.line.Fit := by
  exact BSD.P2.Pencil.line_isGeom.fit

end OAI.NumberTheory.BirchSwinnertonDyer
