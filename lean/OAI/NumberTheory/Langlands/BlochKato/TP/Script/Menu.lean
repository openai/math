module

public import OAI.NumberTheory.Langlands.Shape
public import Mathlib.Data.Fintype.EquivFin

/-!
# Finite layouts used in Script
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

/-- Finite layouts needed: nonempty prefixes, and a pair. -/
inductive Menu
| pref (n : ℕ)
| pair

namespace Menu

abbrev α (m : Menu) : Type :=
  Menu.rec (fun n => Fin (n+1)) Bool m

abbrev comb (n : ℕ) : Shape :=
  Nat.rec Shape.leaf (fun _ => Shape.pair .leaf) n

abbrev s (m : Menu) : Shape :=
  Menu.rec comb (.pair .leaf .leaf) m

instance (m : Menu) : Fintype m.α :=
  Menu.rec (motive := fun m => Fintype m.α)
    (fun n => inferInstanceAs (Fintype (Fin (n+1))))
    (inferInstanceAs (Fintype Bool)) m

def combE (n : ℕ) : (comb n).pos ≃ Fin (n+1) := by
  refine Fintype.equivOfCardEq ?_
  rw [Fintype.card_fin]
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Unit ⊕ _) = _
    rw [Fintype.card_sum, ih, Nat.add_comm]
    rfl

def pairE : (Unit ⊕ Unit) ≃ Bool where
  toFun := Sum.elim (fun _ => false) (fun _ => true)
  invFun b := if b then Sum.inr () else Sum.inl ()
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

abbrev e (m : Menu) : m.s.pos ≃ m.α :=
  Menu.rec (motive := fun m => m.s.pos ≃ m.α) combE pairE m

end Menu

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
