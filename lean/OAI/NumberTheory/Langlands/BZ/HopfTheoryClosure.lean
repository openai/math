module

public import OAI.NumberTheory.Langlands.BZ.HopfTheory
import OAI.NumberTheory.Langlands.BZ.HopfProof
import OAI.NumberTheory.Langlands.BZ.LengthTheoryClosure
import OAI.NumberTheory.Langlands.BZ.PairTheoryClosure
import OAI.NumberTheory.Langlands.BZ.LowerAssociationClosure
import OAI.NumberTheory.Langlands.BZ.GridTheoryClosure
import OAI.RepresentationTheory.Langlands.GK.Closure

/-!
# Closure for HopfTheory
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open RepresentationTheory.Langlands

theorem hopfTheory : AllHopfTheory := by
  intro K _
  let := lengthTheory K
  let := pairTheory K
  let := lowerAssociation K
  let := gridTheory K
  let := GK.theory
  exact hopf_of_grid

end OAI.NumberTheory.Langlands.BZ
