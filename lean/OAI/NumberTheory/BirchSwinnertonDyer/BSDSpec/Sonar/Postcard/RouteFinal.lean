module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Route
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Route.Certify

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard

open BSD Trace

theorem routeResult (K : Type) [Field K] [NumberField K] [Places K] :
    RouteResult (standard K) := by
  exact Route.result K

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard
