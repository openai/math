module

public import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.Topology.Langlands.LatticeFiniteLimit

/-! Closed cuts algebra. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Set
variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] [MetricSpace L] [RankMetric L]

structure ClosedCuts (P : L → Prop) : Prop where
  closed : IsClosed {x | P x}
  bot : P ⊥
  top : P ⊤
  sup {x y} : P x → P y → P (x ⊔ y)
  inf {x y} : P x → P y → P (x ⊓ y)

namespace ClosedCuts

open Topology.Langlands

variable {P : L → Prop} (h : ClosedCuts P)
include h

attribute [local instance] RankMetric.supConvergenceClass

theorem join {ι : Sort*} {f : ι → L} (hf : ∀ i, P (f i)) : P (⨆ i, f i) :=
  closed_iSup h.closed h.bot h.sup hf

theorem ge {F : Score L} (hf : ∀ s, P (F.gt s)) (t : ℝ) : P (F.ge t) :=
  h.closed.mem_of_tendsto (F.tendsto_gt_left t) (.of_forall hf)

theorem scale {F : Score L} (hf : ∀ s, P (F.ge s)) (c s : ℝ) :
    P ((F.scale c).ge s) := by
  apply h.ge
  intro t
  erw [Score.scale, Score.gt_map]
  exact h.join fun _ => h.join fun _ => hf _

theorem add {F G : Score L} (hf : ∀ s, P (F.ge s)) (hg : ∀ s, P (G.ge s)) (s : ℝ) :
    P ((F + G).ge s) := by
  apply h.ge
  intro t
  rw [Score.gt_add]
  exact h.join fun _ => h.join fun _ => h.inf (hf _) (hg _)

theorem interp {F G : Score2 L} (hf : ∀ s, P (F.ge s)) (hg : ∀ s, P (G.ge s))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    P ((interp F G t).ge s) := by
  rw [Score2.interp_eq _ _ ht.1 ht.2]
  exact h.add (h.scale hf _) (h.scale hg _) s

end ClosedCuts
end OAI.NumberTheory.Langlands.ArithmeticShtukas
