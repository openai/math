module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
public import OAI.NumberTheory.Langlands.WireSys.Action
public import OAI.NumberTheory.Langlands.Optimized
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.OptimizerLaws

/-!
# Regularity from kernel optimization

Thus applies at any good kernel source, in particular one from
a full phase.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable {R : Arith} [R.Coherent]

namespace Arith.Bundle

theorem payoff_eq_reward (A : R.Bundle) (J : CutTilt A.Cut) (x : ℝ) (p : A.Cut) :
    A.payoff J x p = (A.degree + J.degree).reward (-x) p := by
  simp only [payoff, Degree.reward, Degree.add_apply, degree_apply, CutTilt.degree_apply,
    CutTilt.bonus, inf_comm p, neg_mul, EReal.coe_neg, sub_eq_add_neg]

end Arith.Bundle

namespace Sample.OptimizerLaws

open Arith

variable {P : PrimePlaces R} {G : Type} [Group G] [TopologicalSpace G]
    {s : Sample P G} (hs : s.OptimizerLaws)

include hs

theorem exists_payoff {A : R.Bundle} (ha : A.Neutral) (J : CutTilt A.Cut)
    (h : J.Uses (s.Core A)) (x : ℝ) :
    ∃ q, s.Core A q ∧ ∀ p, A.payoff J x p ≤ A.payoff J x q := by
  obtain ⟨q, hq, hopt⟩ := hs.optimum ha J h (-x + J.weightSum)
  rw [← opts_tilt] at hopt
  refine ⟨q, hq, fun p => ?_⟩
  rw [A.payoff_eq_reward, A.payoff_eq_reward, hopt.2]
  exact Degree.reward_le_optVal _ ⟨bot_le, le_top⟩ _

variable [R.NeutralTensor] [IsTopologicalGroup G]

theorem D_optimized : s.D.sub.Optimized := by
  apply s.D.sub.arithModel.optimized_of_dominates
  intro X J x p
  let J' : CutTilt (R.ofN X).Cut := s.D.sub.arithModel.tilt J
  have hu : J'.Uses (s.Core (R.ofN X)) := by
    intro q hq
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hq
    exact (hs.toAction.D_mem (s.D.sub.incl e.2)).mp (s.D.sub.incl_mem e.2)
  obtain ⟨q, hq, opt⟩ := hs.exists_payoff (R.neutral_ofN X) J' hu x
  have hm := (hs.toAction.D_mem (X := X) q).mpr hq
  exact ⟨⟨q, hm⟩, opt p⟩

theorem D_scales : s.D.ScalesDegree := by
  intro z X p hp
  rw [hs.toAction.D_eval]
  exact hs.d_act ((hs.toAction.D_mem p).mp hp) z

theorem D_regular : s.D.sub.Regular where
  coherent := inferInstanceAs R.Coherent
  complete := hs.toAction.D_complete
  optimized := hs.D_optimized
  dense X := by
    let : s.D.sub.arithModel.R.Coherent := inferInstanceAs R.Coherent
    exact hs.D_optimized.dense fun p =>
      ((hs.toAction.D_mem _).mp (s.D.sub.incl_mem p)).visible

theorem D_dense : s.D.sub.CodesDense := hs.D_regular.dense

end Sample.OptimizerLaws
end OAI.NumberTheory.Langlands.ArithmeticIntersections
