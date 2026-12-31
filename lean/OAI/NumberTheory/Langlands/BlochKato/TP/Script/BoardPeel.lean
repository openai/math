module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board.BoardLeft
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.BoardTensor
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.PigmentView
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Slice identification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open CategoryTheory.Langlands

open scoped Ac

open ArithmeticGeometry.Langlands.Script ED Poles
open scoped Scalar

variable {α P V : Type} [AddCommGroup P] [Lattice P]
variable {C : Ac.{0}} [Abel C]

variable [Tensor C] [TensorExact C]
variable (s : Shape) (e : s.pos ≃ α) (m : α → Panel C P V)

theorem Panel.board_peel : (Panel.board s e m).Peel m :=
  fun k _ q => pigment_unary e (fun i => (m i).grid) (fun i => (m i).ink) k q

theorem Board.Peel.left {m : α → Panel C P V} {b : Board C α P V}
    (hb : b.Peel m) (T : C) : (b.left T).Peel m := by
  intro k _ q
  obtain ⟨S, v, h⟩ := hb k q
  let w := b.grid.viewMap _ (tLeft_exact T)
  let a : AI ((tRight S).seq (tRight T)) (tRight (S ⊗ₒ T)) :=
    ⟨fun X => tAssoc X S T, fun f => tAssoc_nat₁ f S T⟩
  let d : AI ((tRight S).seq (tRight T)) ((tRight S).seq (tLeft T)) :=
    ⟨fun X => tBraid (X ⊗ₒ S) T, fun f => tBraid_nat (f ▷ₐ S) (aid T)⟩
  let e := a.symm.trans d
  refine ⟨_, (v.trans w).pre (tRight_exact _) e, fun p l => ?_⟩
  refine (e.pre_colVia (tRight_exact _) (v.trans w).exactF ((v.trans w).frame p) _).trans ?_
  refine ((tRight S).colVia_seq _ v.exactF w.exactF _ _).trans ?_
  rw [h]
  exact (tLeft T).colVia_refl _

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
