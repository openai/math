module

public import OAI.AlgebraicGeometry.Langlands.Berk.CurvesAPI.CurveAPI
import OAI.AlgebraicGeometry.Langlands.Berk.Complete
import OAI.AlgebraicGeometry.Langlands.Stability.AffinoidClosure

/-! # Closure of local curve geometry -/

public section

noncomputable section
set_option autoImplicit false

namespace OAI.AlgebraicGeometry.Langlands.Berk

theorem curvesAPI : CurvesAPI := by
  exact of_stability Stability.curveThm

end OAI.AlgebraicGeometry.Langlands.Berk
