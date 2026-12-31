module
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeAPI
public import OAI.NumberTheory.Langlands.Serre.AbelDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ALim.Retrim
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Wide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FoundExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UIOperations
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PassLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PoleComplete

/-!
# Assembling the limit theorems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

attribute [local instance] DeviationAPI.proof


variable [TrimAPI] [Serre.Available.{0}] [EnvelopeAPI]
    (complete : ∀ R : Arith, FormComplete R → Complete R)
include complete

theorem existsLimits : LimitsAPI := by
  have wide {I : Type} (U : UFrame I) (R : I → Arith) [U.CI] [∀ i, Compatible (R i)] :
      ∃ (L : Arith) (_ : ALim U R (Map.id L)), Compatible L ∧ Complete L ∧ SizeProfile R L := by
    obtain ⟨D⟩ := Found.exists_found U R
    obtain ⟨L,l,h⟩ := Found.wide D (uiClosed ..)
    exact ⟨L,l,l.compatible, complete L l.formComplete, h⟩
  refine ⟨wide, fun U R _ _ => ?_⟩
  obtain ⟨L,l,h₁,h₂,h₃⟩ := wide U R
  obtain ⟨T,s,same,str,coh,den,tr,sz⟩ := TrimAPI.trim L
  obtain ⟨k⟩ := ALim.retrim str same (reg_of_coherent _) l
  have := k.compatible
  have := complete T k.formComplete
  exact ⟨T,L,s,k,{},tr,h₁,h₂,(fun κ hi h => sz _ (Found.powSize U hi) (h₃ κ hi h)),h₃⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
