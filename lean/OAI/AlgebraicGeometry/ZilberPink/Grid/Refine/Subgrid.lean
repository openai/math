module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Blocks
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Proof.RecursionProof

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [Nonempty Arena]

namespace Base
variable [M : World] [Arith M] [BandRules M] {e : ★ Engine}

structure Subgrid (b : Base e) : Prop extends Mid b where
  block (p q : ℤ) : b.Block p q

namespace Subgrid
variable {b : Base e} (m : b.Subgrid)
include m

theorem exact_cell (i j) :
    b.node i ⊓ b.node j = b.node (i ⊓ j) ∧
    b.node i ⊔ b.node j = b.node (i ⊔ j) := by
  refine OAI.NumberTheory.Transcendence.PeriodBounds.Grid.PuiseuxBounds.paste _ ?_ ?_ _ _
  · rintro ⟨p,q⟩
    change b.N p q ⊓ b.N (p+1) (q + -1) = b.N (p-0) (q-1)
    rw [inf_comm,sub_zero,← sub_eq_add_neg]
    simpa only [sub_add_cancel] using (m.block p (q-1)).inf
  · rintro ⟨p,q⟩
    change b.N p q ⊔ b.N (p+1) (q + -1) = b.N (p+1) (q+0)
    rw [sup_comm,add_zero,← sub_eq_add_neg]
    simpa only [sub_add_cancel] using (m.block p (q-1)).sup

theorem mono : Monotone b.node :=
  fun i j le => inf_eq_left.mp (by rw [(m.exact_cell i j).1, inf_eq_left.mpr le])

theorem weight (i) : tally (b.node i) = i.1 + (i.2:★ ℝ) := by
  rw [← Int.cast_add]; exact (m.block ..).bottom

theorem focus (P : ℕ) {i} (a : south P ≤ i) (z : i ≤ north P) :
    Focused (24*P) (b.node i) := by
  rcases i with ⟨p,q⟩
  change -P ≤ p ∧ -P ≤ q at a
  change p ≤ P ∧ q ≤ P at z
  rcases P.eq_zero_or_pos with rfl|g
  · obtain ⟨rfl,rfl⟩ : p=0 ∧ q=0 := by omega
    exact m.zero_focus.mono (by norm_num)
  refine (m.block p q).low.mono ?_
  exact_mod_cast (show pathWidth p q ≤ 24*P by unfold pathWidth; omega)

theorem turn_node (i) : conj (b.node i) = b.node i.swap := by
  have eq (j) : conj (b.node (1-j,j)) = b.node (j,1-j) := by
    simpa [row,N] using m.toMid.row_turn j
  rcases i with ⟨p,q⟩
  change conj (b.node (p,q)) = b.node (q,p)
  rcases le_total (p+q) 1 with lo|hi
  · have pq : ((1-(1-p),1-p) : ℤ × ℤ) ⊓ (1-q,q) = (p,q) := by ext <;> simp <;> omega
    rw [← pq, ← (m.exact_cell ..).1,conj_inf,eq,eq,(m.exact_cell ..).1]
    congr 1
    ext <;> simp <;> omega
  · have pq : ((1-(1-p),1-p) : ℤ × ℤ) ⊔ (1-q,q) = (p,q) := by ext <;> simp <;> omega
    rw [← pq, ← (m.exact_cell ..).2,conj_sup,eq,eq,(m.exact_cell ..).2]
    congr 1
    ext <;> simp <;> omega

end Subgrid
end Base

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
