module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.OrderDistance

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid

open Set
variable {Z : Type*} [Lattice Z]
variable {p u v x y x' y' : Z}

def Duo (p u v : Z) : Prop := u ⊓ v = p

namespace Duo
variable (h : Duo p u v)
include h

theorem eq : u ⊓ v = p := h
theorem symm : Duo p v u := (inf_comm ..).trans h
theorem left : p ≤ u := h.eq.ge.trans inf_le_left
theorem right : p ≤ v := h.eq.ge.trans inf_le_right
theorem sub (hx : x ∈ Icc p u) (hy : y ∈ Icc p v) : Duo p x y :=
  le_antisymm ((inf_le_inf hx.2 hy.2).trans h.eq.le) (le_inf hx.1 hy.1)

section
variable [IsModularLattice Z]

theorem first (hx : x ∈ Icc p u) (hy : y ∈ Icc p v) : (x ⊔ y) ⊓ u = x := by
  rw [sup_inf_assoc_of_le y hx.2, (h.symm.sub hy ⟨h.left, le_rfl⟩).eq, sup_eq_left.mpr hx.1]

theorem second (hx : x ∈ Icc p u) (hy : y ∈ Icc p v) : (x ⊔ y) ⊓ v = y := by
  rw [sup_comm,h.symm.first hy hx]

theorem le (hx : x ∈ Icc p u) (hy : y ∈ Icc p v)
    (hx' : x' ∈ Icc p u) (hy' : y' ∈ Icc p v) :
    x ⊔ y ≤ x' ⊔ y' ↔ x ≤ x' ∧ y ≤ y' := by
  refine ⟨fun g => ?_, fun ⟨a,b⟩ => sup_le_sup a b⟩
  constructor
  · rw [← h.first hx hy, ← h.first hx' hy']; exact inf_le_inf g le_rfl
  rw [← h.second hx hy, ← h.second hx' hy']; exact inf_le_inf g le_rfl

private theorem cut (hx : x ∈ Icc p u) (hy : y ∈ Icc p v)
    (hx' : x' ∈ Icc p u) :
    (y ⊔ x) ⊓ (x' ⊔ v) = y ⊔ (x ⊓ x') := by
  rw [sup_inf_assoc_of_le _ (hy.2.trans le_sup_right)]
  congr 1
  conv => lhs; rw [← inf_eq_left.mpr hx.2]
  rw [inf_assoc, inf_comm u, h.first hx' ⟨h.right, le_rfl⟩]

theorem inf (hx : x ∈ Icc p u) (hy : y ∈ Icc p v)
    (hx' : x' ∈ Icc p u) (hy' : y' ∈ Icc p v) :
    (x ⊔ y) ⊓ (x' ⊔ y') = (x ⊓ x') ⊔ (y ⊓ y') := by
  have e := h.symm.cut ⟨h.right,le_rfl⟩ hx' hy'
  rw [inf_eq_right.mpr hy'.2] at e
  rw [← e, ← inf_assoc, sup_comm x, h.cut hx hy hx', sup_comm y]
  exact h.symm.cut hy ⟨le_inf hx.1 hx'.1,inf_le_left.trans hx.2⟩ hy'

end

open Nonstandard
variable [M : World] [Arith M] [ValuedOrder Z]

theorem cost : ht (u ⊔ v) = ht u + ht v - ht p := by
  linarith only [ValuedOrder.balance u v, congrArg ht h.eq]

end Duo

end OAI.AlgebraicGeometry.ZilberPink.Grid
