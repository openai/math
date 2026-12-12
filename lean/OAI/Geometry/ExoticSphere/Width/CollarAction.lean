import OAI.Geometry.Skein.EnhancedSewing.Excision

/-!
A change of endpoint labels acts in one collar and intertwines the two associated gluing maps.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Width

open Skein.EnhancedSewing Manifold.Gluing Manifold.Cutting

variable {b : OpenManifold 2} {Y : Manifold.Collars.OrientedManifold 3}
  {D E : Manifold.Collars.OrientedBody b}
set_option genInjectivity false

structure CollarAction (R : PhasedCategories) (c : Gluing) (s : Manifold.Collars.OrientedCut Y D E)
    (p q : PhasedPoints .lifted b) where
  actingPiece : PhasedSite .lifted
  action : BinaryOp actingPiece (endAt E q) (endAt E p)
  fixes_complement : ∀ y ∉ Set.range E.manifold.innerCollar, action.rightEmbedding.f y = y
  square : OAI.CategoryTheory.BigradedDG.Morita.LocalNilpotence.ActionSquare (c.gluingFunctor R s p) (c.gluingFunctor R s q) (R.binaryOp action)

end Width

end

end OAI.Geometry.ExoticSphere
