module

public import OAI.NumberTheory.Langlands.BaseArtin
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateValue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith

theorem ArithmeticIntersections.Arith.Map.eval_picks_iff [EvalMPAPI] {R S : Arith} (m : Map R S)
    {u v u' v'} (a : m.place u = u') (b : m.place v = v') (e : u'.Eval) :
    (m.eval u u' e).Picks v ↔ e.Picks v' := by
  rw [Place.Eval.Picks, m.eval_len a, e.isState.iso (m.windowIso b _ _)]
  rfl

namespace Base.Preserves

variable [EvalMPAPI] {B C : Base} {m : Map B.R C.R} (h : B.Preserves C m)
include h

theorem ratSector_eval (v e F) :
    B.ratSector v (m.eval _ _ e) F = C.ratSector v e F := by
  unfold ratSector
  exact congrArg Classical.epsilon
    (funext (fun _ => propext (m.eval_picks_iff (h.place _ _) (h.place _ _) _)))

theorem sector_eval (p e F) :
    B.sector p (m.eval _ _ e) F = C.sector p e F := by
  let := inhabitedFinPlace F
  exact congrArg Classical.epsilon
    (funext (fun _ => propext (m.eval_picks_iff (h.place _ _) (h.place _ _) _)))

theorem artin_eval (F p e) :
    (B.artin F).h p (m.eval _ _ e) = (C.artin F).h p e := by
  rw [artin_h, artin_h]
  congr 1
  exact h.sector_eval p e F

end Base.Preserves
end OAI.NumberTheory.Langlands
