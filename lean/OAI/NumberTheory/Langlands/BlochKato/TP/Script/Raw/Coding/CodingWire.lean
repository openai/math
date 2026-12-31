module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.Coding
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridMeet
public import OAI.NumberTheory.Langlands.ULPlan.Sub
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Wire intersections and lengths for coded grids
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open Filter
open scoped Ac

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
variable [Serre.Available.{0}] {U : UFrame I}
variable {P : Type} [Nonempty P]

namespace Raw

namespace Coding

section
variable [SemilatticeSup P]

variable {a : ∀ i, Raw (C i) P} {g : Grid (U.ranked C).cat P}
variable (c : Coding a g)

include c

theorem vol (p : P) :
    Tendsto (fun i => (len (C i)).sb ((a i).w p)) U.f
      (nhds (len _ (g.obj p))) := by
  apply (U.ranked_transfers C (g.obj p)).congr'
  filter_upwards [c.onto p] with i h
  rw [← h.2]
  exact ((len _).rk_monic h.1).symm

theorem range {p q : P} (h : p ≤ q) :
    (g.inc h).range = (U.ranked C).sub (g.obj q)
      (fun i => (c.out q i).pull ((a i).w p)) := by
  obtain ⟨f, e, t⟩ := c.map h
  rw [← e, ← ULPlan.sub_range]
  apply ULPlan.sub_congr_ae
  filter_upwards [t, c.onto p, c.onto q] with i hi hp hq
  rw [← hp.2, ← hi, Mor.range_seq, hq.1.pull_push]

end

variable [Lattice P]
variable {a : ∀ i, Raw (C i) P} {g : Grid (U.ranked C).cat P}
variable (c : Coding a g)
variable {v : P → ℝ}
include c

theorem meet (ha : Sound U v a) : g.Meet := by
  rw [g.meet_iff]
  intro p q r hp hq
  rw [c.range, c.range, c.range, ← ULPlan.sub_inf]
  apply ULPlan.sub_congr_ae
  filter_upwards [ha.inf p q] with i h
  rw [h, Mor.pull_inf]

theorem len_eq (ha : Sound U v a) (p : P) :
    len _ (g.obj p) = v p :=
  tendsto_nhds_unique (c.vol p) (ha.vol p)

end Coding
end Raw

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
