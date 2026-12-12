import OAI.Geometry.Skein.EnhancedSewing.Excision
import OAI.Geometry.Skein.SeamAction.BoundaryPieces

/-!
A bicollar specifies a seam in a manifold with empty marked boundary.
-/

/-! The seam in the blank hall. -/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function
open Skein.EnhancedSewing

variable {Y : Manifold.Collars.OrientedManifold 2} {M : Manifold.Collars.OrientedManifold 3}

def Manifold.Collars.InteriorCuts.OrientedBicollar.seam
    (w : Manifold.Collars.InteriorCuts.OrientedBicollar Y M) (h : PhaseMode) :
    Seam (closedSite h M) Y where
  band := w.band
  proper := w.proper
  away := disjoint_right.mpr (by rintro _ ⟨⟨x, _⟩, _⟩; cases x)

namespace Skein.SeamAction.Cutting

variable {P Q : BoundaryPiece Y}

def seam (S : Cutting P Q) (h : PhaseMode) : Seam (closedSite h S.whole) Y :=
  S.splittingData.seam h

end Skein.SeamAction.Cutting

end

end OAI.Geometry
