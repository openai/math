module
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Here
public import OAI.NumberTheory.BSD.RADCOM.ST.Rotation
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.GoodSet

/-!
# Evaluations for rotation systems

Uses an abbreviation so `(W.evalBase P).Ω p` reduces to
`(W.place (some p.val)).Ev` and `p : (W.evalBase P).good` is
interchangeable with `p : P`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

abbrev evalBase [EvalTheory] (W : Coh) [W.Here] (P : GoodSet) : EvalBase where
  good := P
  cofinite := P.cofinite
  Ω p := (W.place (some p.val)).Ev
  μ p := (W.place (some p.val)).law
  prob _ := inferInstance

end OAI.NumberTheory.BSD.RADCOM.Coh
