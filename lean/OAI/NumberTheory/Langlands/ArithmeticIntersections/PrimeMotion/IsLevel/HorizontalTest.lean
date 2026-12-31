module

public import OAI.NumberTheory.Langlands.LevelActionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSample
public import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction

/-! The horizontal test, Paper 2 `fc:lev:horizontal-test`. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel

open TimeGroup

variable [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.SingleLevelActionAPI] {B : Base} [B.Valid]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G] {m : PrimeMotion B.P G}

theorem horizontal_test (h : m.IsLevel) (X : B.R.N)
    (p : B.R.wires.pred X) (F : TimeGroup G → (B.R.ofN X).Cut) :
    (F 1 = p ∧ Continuous F ∧
      (∀ z, (B.R.ofN X).Cheap (fun n => F (z * tauBack n))) ∧
      m.sample.Matching (B.R.ofN X) F) ↔
      (m.D.sub.mem p ∧ ∀ z, F z = m.D.eval z p) := by
  change _ ↔ (m.sample.D.sub.mem p ∧ ∀ z, F z = m.sample.D.eval z p)
  simp only [h.sampleAction.D_mem, h.sampleAction.D_eval]
  constructor
  · rintro ⟨rfl,hc,hp,hm⟩
    have hf : m.sample.IsCoreFamily _ F :=
      ⟨B.R.neutral_ofN _, fun _ => Arith.Bundle.visible_of_dense _ _, hc, hp, hm⟩
    exact ⟨hf.core_one, h.sampleAction.eq_act hf⟩
  · rintro ⟨hp,he⟩
    rw [funext he]
    exact ⟨hp.act_one, hp.family.continuous, hp.family.cheap, hp.family.matching⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
