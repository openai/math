module

public import OAI.NumberTheory.Langlands.BZ.GenericTheory
import OAI.NumberTheory.Langlands.BZ.SupportTheoryClosure
import OAI.NumberTheory.Langlands.BZ.HopfTheoryClosure
import OAI.NumberTheory.Langlands.BZ.WhTheoryClosure
import OAI.NumberTheory.Langlands.BZ.GenericProof
import OAI.RepresentationTheory.Langlands.GK.Closure
import OAI.RepresentationTheory.Langlands.Mirabolic.Closure

/-!
# Closure for GenericTheory
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open RepresentationTheory.Langlands

theorem genericTheory : AllGenericTheory := by
  intro K _
  let := supportTheory K
  let := hopfTheory K
  let := whTheory K
  let := GK.theory
  let := Mirabolic.theory
  exact genericTheory_of K

end OAI.NumberTheory.Langlands.BZ
