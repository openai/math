module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Lifts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Lifts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Unions
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Retarget
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Timber

/-! # Jensen markings lift through physical Transfer -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable
open Arith Selection Meters

theorem Transfer.lifts_core [HaveSun] [Digit.ShellAPI] {I : Type} {U : UFrame I}
    {A : I → Base} {B : Base} [∀ i, Full (A i).R] [Full B.R]
    {r : Base.Relay U A B} {T : I → PlaceTower} {T' : PlaceTower}
    {P : ∀ i, Portable (A i) (T i)} {Q : Portable B T'}
    (t : Transfer r P Q) (hp : ∀ i, Timber (P i)) (hq : Q.Correct) :
    Marking.Lifts r (fun i => (P i).marking) Q.marking := by
  apply Marking.lifts_iSup
  intro w p
  refine Run.liftsOfPrints r (fun L => t.junction.row (PhysSG.slot w L))
    (fun i => ((P i).run w).retarget T')
    (hq.fired w) (hq.correct w) (Set.mem_univ p) (t.sample w p)
    (Filter.Eventually.of_forall ?_) (Physical.stencil_valid T')
  intro i ω L x
  refine ⟨w.prop.le, fun z => ?_, ?_⟩
  · generalize x z = a
    cases a
    exact (hp i).sample_sq w ω _
  · intro y z b
    generalize x y = a
    generalize x z = c
    intro h
    have eq (t : Physical.samples.Draw _ L) :
        (((P i).run w).retarget T').dab ω t =
          (((P i).run w).castEval ω).eval (t.term Physical.shots) := by cases t; rfl
    rw [eq,eq]
    exact (hp i).test w ω (Physical.Test.change h _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable
