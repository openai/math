module

public import OAI.NumberTheory.Langlands.Zoom
import OAI.CategoryTheory.Langlands.GeneratorMap.Test.GeneratorExtend
import OAI.CategoryTheory.Langlands.ZoomProof.Whisk.ZoomAct
import OAI.CategoryTheory.Langlands.ZoomProof.Shift.ZoomShift
import OAI.NumberTheory.Langlands.MoveRank
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AFExact

/-! Zooming via the generator extension theorem. -/

noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.CategoryTheory.Langlands.ZoomProof

open Mor
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] {F : AF N C}
  {A : Active F} {r : N → ℝ}


omit [Tensor N] in
private theorem lift (cov : EpiGenerates F.obj) {s : ℝ} (nn : 0 ≤ s)
    (φ : N → N) (a : ∀ {i j}, Mor (F i) (F j) → Mor (F (φ i)) (F (φ j)))
    (one : ∀ i, a (aid (F i)) = aid _)
    (seq : ∀ {i j k} (f : Mor (F i) (F j)) (g : Mor (F j) (F k)),
      a (f ≫ₐ g) = a f ≫ₐ a g)
    (add : ∀ {i j} (f g : Mor (F i) (F j)), a (f+g) = a f + a g)
    (rk : ∀ {i j} (f : Mor (F i) (F j)), (len C).rk (a f) = s * (len C).rk f) :
    ∃ l : AF C C, l.Scales s ∧ Nonempty (Gate F l φ a) := by
  let T : GeneratorMap F.obj C := ⟨fun i => F (φ i), a, one, seq, add⟩
  have h : T.Test s := ⟨cov, rk⟩
  obtain ⟨l, hl, ⟨v⟩⟩ := h.extend nn
  refine ⟨l, hl, ⟨⟨hl.exact.rightExact, fun i => (v.iso i).symm, ?_⟩⟩⟩
  intro i j f
  change _ ≫ₐ (v.iso j).inv = (v.iso i).inv ≫ₐ T.map f
  apply (v.iso j).hom_monic.cancel.mp
  rw [seq_assoc (v.iso i).inv, v.natural]
  simp

end OAI.CategoryTheory.Langlands.ZoomProof

namespace OAI.CategoryTheory.Langlands

open ZoomProof
open scoped Ac

public theorem zoomKit : ZoomKit where
  exists_zoom {N C} _ _ _ {F} A r cov nn scale := by
    choose l hl hg using fun y => ZoomProof.lift (F := F) cov (nn y) (· ⊗ₒ y)
      (fun f => A.wr f y)
      (fun i => A.wr_aid i y)
      (fun f g => A.wr_seq f g y)
      (fun f g => A.wr_add f g y)
      (fun f => (scale f y).trans (mul_comm ..))
    let W : Whisk A r := ⟨cov, l, hl, fun y => (hg y).some⟩
    exact ⟨W.zoom⟩
  exists_move {N C} _ _ _ {F} {_ A r} D Z cov m := by
    obtain ⟨l, hl, ⟨g⟩⟩ := ZoomProof.lift (F := F) cov zero_le_one (fun i => i)
      (fun f => D.move m f) (D.move_aid m) (D.move_seq m) (D.move_add m)
      (fun f => (D.rk_move m f).trans (one_mul _).symm)
    let H : Shift D m := ⟨cov, l, hl, g⟩
    exact ⟨H.zoomMove Z⟩

end OAI.CategoryTheory.Langlands
