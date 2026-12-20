module

public import OAI.NumberTheory.BSD.C05.Grid.Pad.Concrete
public import OAI.NumberTheory.BSD.C05.TensorWall.Defs

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05.Padding
open ShaFiniteness Stage

abbrev wallSlot {α : Type} (W : Herm α ℝ) : PVtx α := ⟨⊥, W⟩

lemma wallHas {α : Type} (p : WallPos α ℝ) {U V : Herm α ℝ} (h : U + p.weight = V) :
    (pShape α).Has (wallSlot U) (.ofAdd p) (wallSlot V) :=
  ⟨le_rfl, h⟩

variable {b : Type} [Finite b] {C : Stage} [C.Tensor]

lemma wallSplit {U V : Herm b ℝ} {W} (h : U.block V = W) :
    (padShape b).VSplit (wallSlot U) (wallSlot V) (wallSlot W) :=
  ⟨by simp, h.symm⟩

/-- Identify the padding at empty faces with the given wall. -/
structure FromWall (P : Pad b C) (Y : TensorWall ℝ C) where
  iso (l : Layer) (U : Herm (l.axes b) ℝ) : (P.layer l).obj (wallSlot U) ≅ₒ Y.obj U
  wall (l : Layer) (p : WallPos (l.axes b) ℝ)
      {U V : Herm (l.axes b) ℝ} (h : U + p.weight = V) :
    (iso l V).hom ∘ₒ (P.layer l).map _ (wallHas p h) =
      (Y.D p).run U V ∘ₒ (iso l U).hom
  split {U V : Herm b ℝ} {W} (h : U.block V = W) :
    (iso .single U).hom ⊗ₕ (iso .single V).hom ∘ₒ (P.split (wallSplit h)).hom =
      (Y.split h).hom ∘ₒ (iso .double W).hom

end OAI.NumberTheory.BSD.C05.Padding
