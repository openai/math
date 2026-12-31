module

public import OAI.NumberTheory.Langlands.FiniteArtinTheory.FiniteArtinAPI

import OAI.NumberTheory.Langlands.FiniteArtin.ArtinCharge
import OAI.NumberTheory.Langlands.ArtinCoeff
import OAI.NumberTheory.Langlands.FiniteArtin.ArtinShift
import OAI.NumberTheory.Langlands.FiniteHecke
import OAI.NumberTheory.Langlands.ArtinClosure
import OAI.NumberTheory.Langlands.LocalWeil.WeilClosure
import OAI.NumberTheory.Langlands.ParamFamilyClosure
import OAI.NumberTheory.Langlands.GlobalReciprocityClosure
import OAI.NumberTheory.Langlands.LocalReciprocityClosure
import OAI.NumberTheory.Langlands.RamificationClosure

public section

namespace OAI.NumberTheory.Langlands

theorem finiteArtinTheory : FiniteArtinTheory := by
  have := ParamFamily.eulerTheory
  have := ParamFamily.inductionTheoryClosed
  have := LocalWeil.indFiniteAPI
  have := artinTheory
  have := localReciprocity
  have := globalReciprocity
  have := localRamificationLaw
  refine FiniteArtinTheory.mk_of ?_ finiteHeckeLaw
  intro K _ _ _ P i
  exact {
    coeff w h j := h ▸ FiniteArtin.coeff P i w j
    shiftSum := FiniteArtin.shiftSum P i
    neg := rfl
    logQ := FiniteArtin.logQ P i
  }

end OAI.NumberTheory.Langlands
