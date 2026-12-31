module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Bare.CellPad

/-!
# Passing through a short exact sequence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Bare

open CategoryTheory.Langlands

open scoped Ac
open LForm

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  {Ω : Type} {P Q U V : FG C} {L : LForm P} {M : LForm Q}
  {x : Ω → Cell L} {y : Ω → Cell M}

theorem Pads.step (h : Pads x y) {i : Mor U P} {p : Mor P V} (s : ShortExactA i p) :
    ∃ (U' V' : FG C) (j : Mor U' Q) (q : Mor Q V') (t : ShortExactA j q),
      Pads (fun a => Cell.restrict s.monic (x a)) (fun a => Cell.restrict t.monic (y a)) ∧
      Pads (fun a => Cell.project s.epic (x a)) (fun a => Cell.project t.epic (y a)) := by
  obtain ⟨D,Z,e,n,h0,h⟩ := h
  let j := (tRight D).map i ≫ₐ e.hom
  let q := e.inv ≫ₐ (tRight D).map p
  have t : ShortExactA j q :=
    (tRight_exact D s).of_iso (.refl _) e (.refl _) (by simp [j]) (by simp [q])
  refine ⟨_,_,_,_,t,?_,?_⟩
  · have f (u : Cell L) (v : Cell M)
        (a : CForm.reframe e (Cell.tensor u (0 : Cell Z)).val = v.val) :
        CForm.reframe (.refl _) (Cell.tensor (Cell.restrict s.monic u) (0 : Cell Z)).val =
          (Cell.restrict t.monic v).val := by
      rw [Cell.val_restrict, ← a, Cell.val_tensor, Cell.val_tensor, Cell.val_restrict,
        CForm.reframe_refl, CForm.restrict_tensor]
      refine eq_of_forall_le_iff fun z => ?_
      rw [CForm.le_restrict, CForm.le_restrict, CForm.integral_to_reframe]
      simp [j]
    exact ⟨_,Z,.refl _,n,by simpa only [Cell.restrict_zero] using f _ _ h0,
      fun a => f _ _ (h a)⟩
  · have f (u : Cell L) (v : Cell M)
        (a : CForm.reframe e (Cell.tensor u (0 : Cell Z)).val = v.val) :
        CForm.reframe (.refl _) (Cell.tensor (Cell.project s.epic u) (0 : Cell Z)).val =
          (Cell.project t.epic v).val := by
      rw [Cell.val_project, ← a, Cell.val_tensor, Cell.val_tensor, Cell.val_project,
        CForm.reframe_refl, CForm.project_tensor]
      refine eq_of_forall_ge_iff fun z => ?_
      rw [CForm.project_le, CForm.project_le, CForm.integral_from_reframe]
      simp [q]
    exact ⟨_,Z,.refl _,n,by simpa only [Cell.project_zero] using f _ _ h0,
      fun a => f _ _ (h a)⟩

lemma Pads.dry (h : Pads x y) (a : Ω) (e : x a = 0) : y a = 0 := by
  obtain ⟨_,_,_,_,h0,h⟩ := h
  exact EBT.Cell.ext (by rw [← h, e, h0])

end Bare

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
