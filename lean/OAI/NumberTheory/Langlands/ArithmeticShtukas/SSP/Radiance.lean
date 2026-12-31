module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Prize
public import OAI.NumberTheory.Langlands.IntegerDb
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.DG.IntegerStepComplete

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

open DG

variable [Db.Law] [BUP.Law]
variable {I : Type} {U : UFrame I} [U.CI]

/-- Recognize a step, hence the completeness criterion
for its graded price. -/
lemma StepOrigin.complete {C : Ac.{0}} [Abel C] [Measured C] [QLinear C]
    (h : StepOrigin U C) :
    (Db.price C).Complete := by
  obtain ⟨D,split⟩ := h
  exact Db.price_step_complete U (fun _ => D) (fun _ _ _ => split _ _)

variable {Λ J : Type} {A B : Ac.{0}} [Tensor A] [Tensor B]
  {V : UFrame J} {Ω : Store.{0}}
  {X : Stock A (Depot U Ω)} {Y : Stock B (Depot V Ω)}
  {g : Gate X Y} {base : J → I} {core : Ω.Region}

/-- Color slot admission for pricing completeness.
Conditional on the Db step completeness theorem in `DG.IntegerStepComplete`. -/
lemma Prize.complete (p : Prize Λ g base core) : (Db.price p.Z.C).Complete :=
  p.origin.complete

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
