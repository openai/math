module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.UL.SpaceDiag
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MinObjective

/-!
# Pulling exact optimization through the diagonal
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter Function
open scoped NNReal ENNReal Topology

private theorem objective {L : Type} [Lattice L] [MetricSpace L] {g : L → ℝ}
    (hc : Continuous g) (hn : ∀ x, 0 ≤ g x)
    (h : ∀ x y, g (x ⊔ y) + g (x ⊓ y) ≤ g x + g y) :
    MinObjective (fun x => ENNReal.ofReal (g x)) where
  lsc := (ENNReal.continuous_ofReal.comp hc).lowerSemicontinuous
  submod x y := by
    rw [← ENNReal.ofReal_add (hn _) (hn _), ← ENNReal.ofReal_add (hn _) (hn _)]
    exact ENNReal.ofReal_le_ofReal (h x y)

namespace Space.UL

variable {I : Type} {U : UFrame I} {S T : Space} (Q : UL U (fun _ => S) T)

theorem pull_fee (h : S.Gauge) {a : Mat} {X : S.pred a} {Y : T.pred a}
    (hy : Q.diag X ≤ Y) {c : ℝ} (hc : 0 ≤ c) :
    ∃ W, X ≤ W ∧ h W + ENNReal.ofReal (c * gap W X) ≤
      Q.gauge (fun _ => h) Y + ENNReal.ofReal (c * gap Y (Q.diag X)) := by
  let f (W : S.pred a) := h W + ENNReal.ofReal (c * gap W X)
  have hf : MinObjective f := by
    refine MinObjective.add (f := fun W => h W) ⟨h.lsc _, h.submod⟩ (objective ?_ ?_ ?_)
    · exact continuous_const.mul (continuous_gap.comp
        (continuous_id.prodMk continuous_const))
    · exact fun W => mul_nonneg hc (gap_nonneg ..)
    · intro x y
      rw [← mul_add, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ hc
      simpa using gap_sup_add_gap_inf x y X X
  have := RankMetric.rankCC_of_completeSpace (S.pred a)
  obtain ⟨W, hW⟩ := (hf.icc (le_top (a := X))).exists_least
  refine ⟨W.val, W.lower, ?_⟩
  let g (W : S.pred a) := ENNReal.ofReal (gap X W)
  have hg : MinObjective g := by
    refine objective (continuous_gap.comp (continuous_const.prodMk continuous_id))
      (gap_nonneg _) ?_
    intro x y
    simpa using gap_sup_add_gap_inf X X x y
  have : f W.val ≤ ⨅ x, ⨅ (_ : g x = 0), f x := by
    apply le_iInf₂
    intro x hx
    rw [show f W.val = ⨅ y : RankIcc (le_top (a := X)), f y.val from hW.1]
    exact iInf_le (fun y : RankIcc (le_top (a := X)) => f y.val)
      ⟨x, by simpa [g] using hx, le_top⟩
  refine this.trans (le_of_tendsto (hf.tendsto_penalty hg) (Eventually.of_forall fun t => ?_))
  obtain ⟨y, rfl, ty⟩ := (Q.gauge_ul fun _ => h).recover Y
  have tf : Tendsto (fun i => f (y i)) U.f
      (𝓝 (Q.gauge (fun _ => h) (Q.cls y) + ENNReal.ofReal (c * gap (Q.cls y) (Q.diag X)))) := by
    apply ty.add
    apply ENNReal.tendsto_ofReal
    apply Tendsto.const_mul
    simp only [RankPP.gap_eq]
    exact Q.tendsto_gap y (fun _ => X)
  have tg : Tendsto (fun i => ENNReal.ofReal t * g (y i)) U.f (𝓝 0) := by
    simp only [g, RankPP.gap_eq]
    simpa using (ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_ofReal ((Q.le_iff (p := fun _ => X)).mp hy))
      (a := ENNReal.ofReal t) (Or.inr ENNReal.ofReal_ne_top))
  rw [← add_zero (_ + ENNReal.ofReal _)]
  exact ge_of_tendsto (tf.add tg) (Eventually.of_forall fun i =>
    iInf_le (fun x => f x + ENNReal.ofReal t * g x) (y i))

end Space.UL

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
