module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Support.Core
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Stitch
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.GerminationClosure

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec

theorem support : Support := by
  exact fun _ h => stitch Point.germination (fun ι _ _ => SE.testClaim (h ι))

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec
