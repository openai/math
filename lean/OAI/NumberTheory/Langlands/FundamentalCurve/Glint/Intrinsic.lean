module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Red
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Based
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Place
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

/-!
# Intrinsic windows

To cover independence in `fc:axes:diagonal-length` (1)
even for realizations of one stage of V on its own.
Evaluations restrict (surjectively) to the original arithmetic;
it's natural to compare readings when evaluations restrict to the same one.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Glint

open ArithmeticIntersections Arith

/-- Two realizations give the same evaluated trial lengths
on wire inputs when evaluations restrict to the same one. -/
def IntrinsicTrials : Prop :=
  ∀ {C : Ac.{0}} [Tensor C] {R S S' : Arith} [R.IsDense]
    {F : TFun C R.B} {G : TFun C S.B} {G' : TFun C S'.B}
    (m : BasedMap F G) (m' : BasedMap F G')
    (v : Place R) {w : Place S} {w' : Place S'}
    (_ : m.place v = w) (_ : m'.place v = w')
    (s : Specialization w) (s' : Specialization w') [s.Good] [s'.Good]
    (e : w.Eval) (e' : w'.Eval)
    (_ : ∀ A, v.IsLocal A → e.len (m.c A) = e'.len (m'.c A))
    {V : C → Type} {I : Type} {X : C}
    (t : PPTrial V I X) (x : ∀ {Y}, V Y → (F.bundle Y).Cut)
    (d : ℝ) (a : I → ℝ),
    e.trialLen s d G.toAF t (fun j => m.cut (x j)) a =
      e'.trialLen s' d G'.toAF t (fun j => m'.cut (x j)) a

end OAI.NumberTheory.Langlands.FundamentalCurve.Glint
