module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Flow.ScaleAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.TrialAverage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.FlowZoom
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales.ScaleEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Amplify.Scale
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Amplify.Zoom

/-!
# Amplification toolkit (closure)

Proofs conditional on simplex, canopy and elementary ambient arithmetical geometry APIs,
for use in mixed flow closure (which discharges them).
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Amplify.Close

open Arith

theorem zoomAPI [HaveCanSpec] : Flow.ZoomAPI := by
  exact Amplify.zoomAPI

theorem trialAverage [HaveCanSpec] [Marking.HullAPI] : TrialAverage := by
  exact Amplify.trialAverage

private theorem back [EvalSimplex] : BackEval
    := by
  intro R v c e'
  obtain ⟨e,rfl⟩ := (v.scales_scale c).eval.surjective e'
  exact ⟨e,(v.scales_scale c).eval_len e⟩

theorem markAPI [Marking.HullAPI] [EvalSimplex] : Marking.ScaleAPI := by
  exact markAPI_of_back back

theorem scaleAPI [HaveCanSpec] [HaveGroupingKit] [EvalSimplex] :
    Flow.ScaleAPI := by
  exact scaleAPI_of_back HaveGroupingKit.grouping back

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Amplify.Close
