module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Source
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog.Basic

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Script

variable {ι T Atom A : Type} [Ring A] (s : Script ι T Atom A)

theorem eval_plug : s.IsEvaluation (Homog.plug s.act) := Homog.plug_single s.act

theorem isEvaluation_iff (f) : s.IsEvaluation f ↔ f = Homog.plug s.act := by
  refine ⟨fun h => RingHom.ext fun p => ?_, fun h => h.symm ▸ s.eval_plug⟩
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ih jh => rw [map_add,map_add,ih,jh]
  | single => rw [h, Homog.plug_single]

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Script
