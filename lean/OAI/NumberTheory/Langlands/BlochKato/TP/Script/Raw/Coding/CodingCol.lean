module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.Coding
public import OAI.NumberTheory.Langlands.ULPlan.Columns
import OAI.NumberTheory.Langlands.ULPlan.ColumnsBasic
import OAI.NumberTheory.Langlands.ULPlan.ConsoleTransfer

/-!
# Columns in a coded grid
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open Filter
open scoped Ac

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
variable [Serre.Available.{0}] {U : UFrame I}
variable {P : Type} [SemilatticeSup P] [Nonempty P]

namespace Raw

namespace Coding

variable {a : ∀ i, Raw (C i) P} {g : Grid (U.ranked C).cat P}
variable (c : Coding a g)
variable {J : Type*} [Finite J]

/-- Read columns clipped to a wire. -/
def cols (p : P) (s : ∀ i, Sb (copies J (a i).Y)) : Sb (copies J (g.obj p)) :=
  (U.ranked C).columns _ (fun i => (bipro.map fun _ => c.out p i).pull (s i))

theorem cols_inc {p q : P} (h : p ≤ q) (s : ∀ i, Sb (copies J (a i).Y)) :
    (bipro.map fun _ => g.inc h).pull (c.cols q s) = c.cols p s := by
  obtain ⟨f, e, t⟩ := c.map h
  rw [← e, cols, cols, ← ULPlan.columns_pull]
  apply ULPlan.Console.take_congr_ae
  filter_upwards [t] with i hi
  rw [← Mor.seq_pull, bipro.map_seq_map, hi]

end Coding
end Raw

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
