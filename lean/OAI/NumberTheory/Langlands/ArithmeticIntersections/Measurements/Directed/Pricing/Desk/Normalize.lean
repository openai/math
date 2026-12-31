module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.DeskBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Player.Rules

/-!
# Desk normalization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace Desk

open Player

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]
variable {w : World I C H} [TableLaw w] {L K S : Label I}
variable {D E : Desk (H × ℝ) L}

theorem absorb (m : Modest w.t L) (D : Desk (H × ℝ) L) (x) :
    (D.play w * agent w x (D.hear x)).Ahead (D.play w) := by
  induction D using Desk.induction with
  | one =>
    rw [hear_one]
    exact blind_unpad _ _
  | leaf y p =>
    by_cases h : y = x
    · subst y
      rw [hear_leaf]
      exact (Sim.absorb_agent x le_rfl).ahead
    · rw [hear_leaf_ne h]
      exact blind_unpad _ _
  | pair D E a b =>
    rw [hear_pair]
    refine ((split_agent m x _ _).left _).trans ?_
    rw [play_pair]
    exact (Sim.shuffle ..).ahead.trans (a.mul b)

theorem absorb_desk (m : Modest w.t L) (h : E.hear ≤ D.hear) :
    (E.play w * D.play w).Ahead (E.play w) := by
  induction D using Desk.induction with
  | one => exact (Sim.unit _).ahead
  | leaf x p =>
    rw [play_leaf]
    exact ((agent_mono w x ((h x).trans (hear_leaf x p).le)).left _).ahead.trans (absorb m E x)
  | pair D D' a b =>
    have k (x) := h x
    simp only [hear_pair, le_inf_iff] at k
    rw [play_pair]
    exact (Sim.rassoc ..).ahead.trans
      (((a fun x => (k x).1).right _).trans (b fun x => (k x).2))

theorem ahead (m : Modest w.t L) (h : E.hear ≤ D.hear) :
    (D.play w).Ahead (E.play w) :=
  ((Sim.pad _).trans (((pad w E).left _).trans (Sim.comm ..))).ahead.trans (absorb_desk m h)

theorem same (m : Modest w.t L) (h : D.hear = E.hear) {z} :
    (D.play w).Attain z ↔ (E.play w).Attain z :=
  ⟨(ahead m h.ge).attain, (ahead m h.le).attain⟩

theorem same_with (m : Modest w.t L) (h : D.hear = E.hear) (P : Player w L) {z} :
    (P * D.play w).Attain z ↔ (P * E.play w).Attain z :=
  ⟨fun a => ahead m h.ge P a, fun a => ahead m h.le P a⟩

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
