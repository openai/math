import OAI.CategoryTheory.BigradedDG.HochschildTrace.DiskTrace
import OAI.Geometry.Skein.SignedDisk.WebSector

/-!
The arc category supplies a covering family and a bound for the complementary trace.
-/

/-! Arc category cover. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Jet

def arcCover (n : ℕ) : JetBounds.CornerEmbedding (JetBounds.arc Skein.SignedDisk.webSectors n) :=
  Algebra.ArcAlgebra.arcCover Skein.SignedDisk.webSectors n

end Jet

end

end OAI.Geometry.ExoticSphere

/-! Sl₂ trace bound. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Jet

theorem complementary_trace_bound : JetBounds.SpinOneBound arcCover :=
  CategoryTheory.BigradedDG.HochschildTrace.disk_firstDiagonalBound Skein.SignedDisk.webSectors

end Jet

end

end OAI.Geometry.ExoticSphere
