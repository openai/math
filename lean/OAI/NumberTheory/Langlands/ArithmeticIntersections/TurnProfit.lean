module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.OptimizerLaws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Drop
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-! Profit of a quotient and translation on the horizontal core. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace Arith.Bundle

variable {R : Arith} [R.Coherent]
variable {A : R.Bundle} {X : A.Cut}

lemma Rational.reward_proj_pull (h : A.Rational X) (V : h.quotBundle.Cut) (x : ℝ) :
    A.degree.reward x (X.proj.pull V) =
      A.degree.reward x X + h.quotBundle.degree.reward x V := by
  have r : rk (X.proj.pull V) = rk X + rk V := by
    rw [Sb.rk_eq, Length.sb_pull, X.proj_epic.range, inf_top_eq, X.ker_proj]
    exact add_comm _ _
  rw [Degree.reward, Degree.reward, Degree.reward, r, mul_add, EReal.coe_add]
  change A.d (X.proj.pull V) + _ = _
  rw [h.d_proj_pull V]
  exact add_add_add_comm ..

lemma Rational.dPlus_drop (h : A.Rational X) (x : ℝ) :
    (A.drop X).dPlus x = h.quotBundle.dPlus x :=
  dPlus_iso (A.drop X) h.quotBundle (.refl _) _

lemma Rational.optVal_top (h : A.Rational X) (x : ℝ) :
    A.degree.optVal X ⊤ x = A.degree.reward x X + (A.drop X).dPlus (-x) := by
  rw [h.dPlus_drop, dPlus_eq_profit, ← Degree.capacity_top]
  apply le_antisymm
  · refine iSup₂_le fun V hV => ?_
    have e : V = X.proj.pull (X.proj.push V) := by rw [Mor.pull_push, X.ker_proj, sup_eq_left.mpr hV.1]
    rw [e, h.reward_proj_pull]
    exact add_le_add le_rfl (Degree.reward_le_capacity _ x le_top)
  · let V := h.quotBundle.degree.topOpt ⊥ ⊤ x
    have hV := (h.quotBundle.degree.topOpt_mem (a := ⊥) (b := ⊤) bot_le x)
    have e : h.quotBundle.degree.reward x V = _ := hV.2
    rw [← Degree.optVal_bot, ← e, ← h.reward_proj_pull]
    apply Degree.reward_le_optVal
    exact ⟨by simpa using X.proj.pull_mono (bot_le (a := V)), le_top⟩

end Arith.Bundle

namespace Sample.OptimizerLaws

variable {R : Arith} [R.Coherent] {P : PrimePlaces R}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {s : Sample P G} {A : R.Bundle} {X : A.Cut}

set_option backward.isDefEq.respectTransparency.types false in
theorem dPlus_drop_act (hs : s.OptimizerLaws)
    (h : s.Core A X) (p : A.Rational X) (z : TimeGroup G) (x : ℝ) :
    A.Rational (s.act A z X) ∧
    (A.drop (s.act A z X)).dPlus (z.scale * x) = z.scale * (A.drop X).dPlus x := by
  have hp : A.degree X ≠ ⊥ := Arith.Bundle.d_ne_bot.mpr p
  have q : A.Rational (s.act A z X) :=
    Arith.Bundle.d_ne_bot.mp ((hs.finite_act h z).mpr hp)
  refine ⟨q,?_⟩
  have hm : s.Problem A X ⊤ [] := ⟨h, hs.core_top h.neutral, le_top, hp, by simp⟩
  have h1 := hs.optVal_act hm z (-x)
  have h2 := hs.reward_act h hm.uses z (-x)
  simp [actTilt, hs.act_top h.neutral] at h1 h2
  rw [q.optVal_top, p.optVal_top, h2, neg_neg, neg_neg] at h1
  have e : A.degree.reward (-x) X =
      ((p.subbundle.deg + -x * rk X : ℝ) : EReal) := by
    change A.d X + _ = _
    rw [p.d_eq_subbundle, EReal.coe_add]
  rw [e] at h1
  norm_cast at h1
  linarith only [h1]

end Sample.OptimizerLaws
end OAI.NumberTheory.Langlands.ArithmeticIntersections
