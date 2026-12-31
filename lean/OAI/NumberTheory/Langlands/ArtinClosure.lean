module

public import OAI.NumberTheory.Langlands.ArtinAPI
import OAI.NumberTheory.Langlands.ArtinPulls
import OAI.NumberTheory.Langlands.Param.ProfiniteBrauerClosure
import OAI.NumberTheory.Langlands.GlobalTateClosure
import OAI.NumberTheory.Langlands.LocalWeil.WeilClosure
import OAI.NumberTheory.Langlands.ParamFamilyClosure
import OAI.NumberTheory.Langlands.GlobalReciprocityClosure
import OAI.NumberTheory.Langlands.LocalReciprocityClosure
import OAI.NumberTheory.Langlands.RamificationClosure

public section

namespace OAI.NumberTheory.Langlands

theorem artinTheory : ArtinTheory := by
  have := ParamFamily.eulerTheory
  have := ParamFamily.inductionTheoryClosed
  have := LocalWeil.indFiniteAPI
  have := localReciprocity
  have := globalReciprocity
  have := localRamificationLaw
  have := Param.finiteBrauer.{0}
  have := globalTate
  exact ArtinTheory.of_pulls hasPulls

end OAI.NumberTheory.Langlands
