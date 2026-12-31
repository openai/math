module

public import OAI.NumberTheory.Langlands.LMS.Solar.Ticks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarEval
public import OAI.NumberTheory.Langlands.LMS.SolarCharge

/-!
# Average of ticks over evaluations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open MeasureTheory

variable {R : Arith} {v : R.Place} [LMS.RevalueAPI.{0}] [LengthComplete R.G] [EvalRank]
    [LMS.CompletionTheory.{0}] [LMS.HaveSections.{0,0}] [LMS.JTheory.{0}]
    (s : Specialization v) [s.Good] {A : Row R.B}

lemma average_J (x : R.generic A) {z : v.system A} {g} (hz : v.sections.Rel z g) :
    LMS.Average v.law (s.solar.J x z) (fun e => (s.evalSolar e).J x (g e)) := by
  refine v.sections.average_charge _ _ (fun a => ?_) x hz
  exact Filter.Eventually.of_forall fun e => s.rep_app e a

lemma average_ticks {z : v.system A} {g} (hz : v.sections.Rel z g) (u : A.bdl.Cut) :
    LMS.Average v.law (s.solar.ticks A z u) (fun e => (s.evalSolar e).ticks A (g e) u) :=
  (s.average_J _ hz).const_mul _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
