module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.PathF
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.GoodFil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow.Finale

/-!
# Holomorphic variation for F⁰ on paths
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP

open Common.TruncPath
open scoped Common.Analytic

/-- For the paths of a smooth connected affine curve, the Hodge filtration
step F⁰ yields holomorphic tests of logarithmic-polynomial growth. -/
public theorem pathF_good (X : QP ℂ) [X.space.IsAffineCurve] (d) (a : X.pt (.id ℂ)) :
    GoodFil X.space d a (X.pathF d a) := by
  exact P6.PathMark.Flow.finale X d a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP
