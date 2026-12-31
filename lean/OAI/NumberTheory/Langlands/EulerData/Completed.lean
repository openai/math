module

public import OAI.NumberTheory.Langlands.EulerData.IsInduction.InductionDefs
public import OAI.NumberTheory.Langlands.EulerData.ExplicitEuler
import OAI.NumberTheory.Langlands.ExplicitData.TraceExt
import OAI.NumberTheory.Langlands.EulerData.Inversion
import OAI.NumberTheory.Langlands.WeilTest
import OAI.NumberTheory.Langlands.EulerData.IsInduction.Induction

public section

open Filter MeasureTheory
open scoped Real

namespace OAI.NumberTheory.Langlands.EulerData

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {D : EulerData K} {E : EulerData L}

private lemma half_eq (hd : D.HasContinuation) (he : E.HasContinuation)
    (h : D.completed = E.completed) {f : ℝ → ℂ} (hf : IsWeilTest f) :
    D.half f = E.half f := by
  have := inversion
  obtain ⟨_,ha,hb⟩ := ((Inversion.half hd hf).and (Inversion.half he hf)).exists
  rw [h] at ha
  exact mul_left_cancel₀ (show (2*π:ℂ) ≠ 0 by simp [Real.pi_ne_zero]) (ha.2.symm.trans hb.2)

lemma explicit_of_completed (hd : D.HasContinuation) (he : E.HasContinuation)
    (h : D.completed = E.completed) : D.explicit = E.explicit := by
  refine ExplicitData.ext_of_trace_eq ?_ rfl
  intro f hf hc
  have ht := IsWeilTest.of_contDiff hf hc
  rw [D.explicit_trace hc, E.explicit_trace hc, trace, trace, half_eq hd he h ht,
    half_eq hd he h ht.comp_neg.conj]

lemma IsInduction.explicit {f : K →+* L} (hi : D.IsInduction f E) {a : ℝ}
    (hd : D.HasGrowth a) (he : E.HasContinuation) : D.explicit = E.explicit :=
  explicit_of_completed (hi.hasContinuation hd he) he (hi.completed_eq hd he)

end OAI.NumberTheory.Langlands.EulerData
