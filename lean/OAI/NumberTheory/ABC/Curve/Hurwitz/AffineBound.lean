module

public import OAI.NumberTheory.ABC.Curve.Hurwitz.Filtration
import OAI.NumberTheory.ABC.Curve.Hurwitz.DiscriminantDegree
import OAI.NumberTheory.ABC.Curve.Hurwitz.LocalBound

/-!
# Affine Hurwitz bound
-/

namespace OAI.NumberTheory.ABC.Curve.Hurwitz

public theorem affine_hurwitz_bound : AffineHurwitzBound :=
  hurwitz_of_fiberDefects Local.fiber_defect_bound

end OAI.NumberTheory.ABC.Curve.Hurwitz
