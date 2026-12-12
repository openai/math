import OAI.Geometry.ExoticSphere.Annulus.TorusCharts
import OAI.Geometry.ExoticSphere.Decomposition.PolygonCaps
import OAI.Geometry.ExoticSphere.Excision.ProductEvaluation
import OAI.Geometry.ExoticSphere.Sweep.WidthTwo
import OAI.Geometry.ExoticSphere.Width.PolygonOperators

/-!
Specialize the polygon operators to the matched tubes and slots in the four-manifold construction.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Width

namespace PolygonOperators

lemma rigid : Excision.sewingEvaluations.sewing.gluing.PreservesSeam :=
  Skein.SeamAction.gluingSystem_rigid

lemma compatibleWithTubes :
    TorusCollar.IndependentOfSlice (Sweep.cyclicSweep Annulus.parallelCores.models) :=
  TorusCollar.independentOfSlice Excision.phaseLift Sweep.bareSweep
    (Excision.Chamber.reflection.cylinderRealization .lifted)
    (Sweep.agreesOnTorus Annulus.parallelCores.models) (TorusCollar.sweepLaws_reparamInvariant
        Sweep.sweep_graph_descent)

lemma symmetric :
    TorusCollar.ReflectionInvariant (Sweep.cyclicSweep Annulus.parallelCores.models) :=
  Sweep.sweep_graph_descent.turn

end PolygonOperators

def polygonOperators :
    Sweep.MatchingOperators Excision.sewingEvaluations
      (Sweep.cyclicSweep Annulus.parallelCores.models)
      (Annulus.TorusCharts.charts Annulus.parallelCores.models).window :=
  PolygonOperators.operators Decomposition.Bars.decomposition Excision.sewingEvaluations
    (Excision.Chamber.reflection.reflects .lifted)
    PolygonOperators.compatibleWithTubes PolygonOperators.symmetric PolygonOperators.rigid
      (Annulus.TorusCharts.charts Annulus.parallelCores.models)

end Width

end

end OAI.Geometry.ExoticSphere
