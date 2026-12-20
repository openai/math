module

public import OAI.NumberTheory.EllipticRank.IPC.Expedition
public import OAI.NumberTheory.EllipticRank.LEX.Stamp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

section
variable {Ω F : Type} {P Q : Flow.Ports} (e : P = Q)

private def tcast (e : P = Q) : Test P Ω → Test Q Ω :=
  cast (congrArg (Test · Ω) e)

private lemma lift_zero : tcast e (0 : Test P Ω) = 0 := by cases e; rfl

private lemma lift_add (T U : Test P Ω) :
    tcast e (T+U) = tcast e T + tcast e U := by cases e; rfl

private lemma lift_mono {T U : Test P Ω} (h : T ≤ U) :
    tcast e T ≤ tcast e U := by cases e; exact h

private lemma lift_pull (T : Test P Ω) (f : F → Ω) :
    tcast e (T.pull f) = (tcast e T).pull f := by cases e; rfl

private lemma lift_stitch {T U : Test P Ω} {C : Exact Ω} (h : T.Stitch C U) :
    (tcast e T).Stitch C (tcast e U) := by cases e; exact h

private lemma lift_exact (d) (f : Ω → F) :
    tcast e (Test.exact d f) = Test.exact d f := by cases e; rfl

end

variable (D) (v : Option P.K.V) {Ω F : Type}

@[simp] lemma test_zero : D.test v (0 : Test _ Ω) = 0 := lift_zero (D.ports v)

lemma test_add (T U : Test _ Ω) :
    D.test v (T+U) = D.test v T + D.test v U := lift_add (D.ports v) _ _

lemma test_mono {T U : Test (P.K.ports v) Ω} (h : T ≤ U) :
    D.test v T ≤ D.test v U := lift_mono (D.ports v) h

lemma test_pull (T : Test _ Ω) (f : F → Ω) :
    D.test v (T.pull f) = (D.test v T).pull f := lift_pull (D.ports v) T f

lemma test_stitch {T U : Test (P.K.ports v) Ω} {C : Exact Ω} (h : T.Stitch C U) :
    (D.test v T).Stitch C (D.test v U) := lift_stitch (D.ports v) h

lemma test_exact (d) (f : Ω → F) :
    D.test v (Test.exact d f) = Test.exact d f := lift_exact (D.ports v) _ _

lemma test_sum {I : Type*} (s : Finset I) (T : I → Test _ Ω) :
    D.test v (∑ i ∈ s, T i) = ∑ i ∈ s, D.test v (T i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s n ih => rw [Finset.sum_insert n,Finset.sum_insert n,test_add,ih]

end Expedition
end OAI.NumberTheory.EllipticRank.IPC
