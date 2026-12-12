import OAI.Geometry.Skein.CouponArray.BarAlgebra
import OAI.Geometry.Skein.CouponArray.CouponCriterion

/-!
The local hypotheses on a bar algebra concern its action at individual output cells and its values
at selected point labels.
-/

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SpatialAlgebra OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory

variable {v : ArrayAction}

structure LocalEquivalences (A : Atom) (X : BarAlgebra v) : Prop where
  barAction {P a b} {f : BarFamily P a b} {x y} (e : v.Acts f x y) (j : Cell b) :
    MarkedDG.CoherentEnd (X.barAction e j).map
  point (c : EdgeColor Topology.Prism.unit) (n : ObjectFamily c) :
    A.test c n → MarkedDG.CoherentEnd ((X.cat c).point n)

end

end OAI.Geometry.Skein.CouponArray
