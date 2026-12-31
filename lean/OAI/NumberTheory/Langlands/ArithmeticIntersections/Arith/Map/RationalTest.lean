module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NetCutTilt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithForm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpecVisible
import OAI.NumberTheory.Langlands.CutTilt.CutTiltNear
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import OAI.NumberTheory.Langlands.Degree.DegreeProfit

/-! # Reduction of strength to rational tests -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

variable {R S : Arith} [Coherent R] [Coherent S] (m : Map R S)

theorem profit_cutTilt_le (A : R.Bundle) (J : CutTilt A.Cut) (t : ℝ) :
    (A.degree + J.degree).profit t ≤
      ((m.bundle A).degree + (J.refMap m.g.sub).degree).profit t := by
  refine Degree.profit_le _ fun x => le_trans ?_ (Degree.net_le_profit _ t (m.g.sub x))
  rw [Degree.net, Degree.net, Degree.add_apply, Degree.add_apply,
    CutTilt.degree_apply, CutTilt.degree_apply, J.bonus_refMap_eq _ x _ (by
      intro p _; rw [← m.exactG.sub_inf, m.rk_g_sub]), m.rk_g_sub]
  exact add_le_add (add_le_add (m.d_le_subCut A x) le_rfl) le_rfl

theorem strong_of_rational_test [IsDense R]
    (h : ∀ (A : R.Bundle) (J : CutTilt A.Cut), J.Uses A.Rational → ∀ t,
      ((m.bundle A).degree + (J.refMap m.g.sub).degree).profit t ≤
        (A.degree + J.degree).profit t) : m.Strong := by
  intro A J t
  change CutTilt A.Cut at J
  change (m.bundle A).tiltSup (J.refMap m.g.sub) _ = _
  rw [Bundle.tiltSup_eq_iSup_net, Bundle.tiltSup_eq_iSup_net, ← Degree.coe_profit,
    ← Degree.coe_profit, EReal.coe_eq_coe_iff]
  refine le_antisymm ?_ (m.profit_cutTilt_le A J t)
  refine le_of_forall_pos_le_add fun ε hp => ?_
  obtain ⟨K, hk, hu⟩ := J.exists_near_uses {X | A.Rational X} (fun _ _ => A.dense _) (half_pos hp)
  linarith only [h A K hu t, hk.symm.profit_sub_le A.degree t,
    (hk.isometry _ m.dist_g_sub).profit_sub_le (m.bundle A).degree t]

open Filter Topology

theorem strong_of_approx [IsDense R]
    (h : ∀ (A : R.Bundle) t, (m.bundle A).tiltSup [] t = A.tiltSup [] t)
    (ap : ∀ (A : R.Bundle) (J : CutTilt A.Cut), J.Uses A.Rational →
      ∃ Q : ℕ → Form A.gen,
        (∀ t, Tendsto (fun n => (Q n).rep.degree.profit t) atTop
          (𝓝 ((A.degree + J.degree).profit t))) ∧
        (∀ n x, (m.bundle A).d x + ↑((J.refMap m.g.sub).bonus x) ≤
          (m.bundle (Q n).rep).d x)) : m.Strong := by
  refine m.strong_of_rational_test fun A J hu t => ?_
  obtain ⟨Q, hq, he⟩ := ap A J hu
  refine ge_of_tendsto' (hq t) fun n => ?_
  have hp := h (Q n).rep t
  rw [Bundle.tiltSup_nil, Bundle.tiltSup_nil, Bundle.dPlus_eq_profit,
    Bundle.dPlus_eq_profit, EReal.coe_eq_coe_iff] at hp
  rw [← hp]
  refine Degree.profit_le _ fun x => le_trans ?_ (Degree.net_le_profit _ t x)
  rw [Degree.net, Degree.net, Degree.add_apply, CutTilt.degree_apply]
  exact add_le_add (he n x) le_rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
