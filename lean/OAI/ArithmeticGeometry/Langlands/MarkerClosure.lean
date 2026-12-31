module

public import OAI.ArithmeticGeometry.Langlands.MarkerAPI
import OAI.ArithmeticGeometry.Langlands.Marker
import OAI.NumberTheory.Langlands.GrunwaldClosure

open OAI.NumberTheory.Langlands

public theorem OAI.ArithmeticGeometry.Langlands.markerAPI_closed : MarkerAPI :=
  letI := grunwaldAPI
  markerAPI
