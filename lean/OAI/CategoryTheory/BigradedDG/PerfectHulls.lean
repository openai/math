import OAI.CategoryTheory.BigradedDG.Morita.PerfectExtensions

/-!
A small perfect hull gives functorial extension across fully faithful generating inclusions.
-/

namespace OAI.CategoryTheory.BigradedDG

noncomputable section

def perfectHulls : Morita.PerfectHulls where
  hull A := A.bundled.perfHull
  extend i F := i.underlying.rightAdjointData.extend F

end

end OAI.CategoryTheory.BigradedDG
