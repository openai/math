module

public import OAI.NumberTheory.Langlands.BZ.PairStep
import OAI.NumberTheory.Langlands.BZ.StringProof
import OAI.NumberTheory.Langlands.BZ.GenericTheoryClosure
import OAI.NumberTheory.Langlands.BZ.HopfTheoryClosure
import OAI.RepresentationTheory.Langlands.GK.Closure
import OAI.RepresentationTheory.Langlands.Mirabolic.Closure

/-!
# Closure for StringTheory (internal)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open RepresentationTheory.Langlands

theorem stringTheory (K : Type) [NontriviallyNormedField K] : StringTheory K := by
  let := genericTheory K
  let := hopfTheory K
  let := GK.theory
  let := Mirabolic.theory
  let := packetTheory_of K
  exact stringTheory_of K

end OAI.NumberTheory.Langlands.BZ
