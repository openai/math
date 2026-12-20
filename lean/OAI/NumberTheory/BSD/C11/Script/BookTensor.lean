module
public import OAI.NumberTheory.BSD.C11.Script.Book
public import OAI.NumberTheory.BSD.C11.Mural.Tensor

/-! # Existence and tensor compatibility of book gradings -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.Book
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {G : Stage} [G.Tensor] [G.TensorFlat] {X Y : G.Obj} {ι J : Type}
  [PartialOrder J] [Finite J]
variable {m : Mural J X Y} (b : Book m)

theorem nonempty (m : Mural J X Y) : Nonempty (Book m) := by
  refine ⟨⟨fun w =>
    (Mural.tensor fun _ => m).change w.leftRepr.symm w.rightRepr.symm, ?_⟩⟩
  intro ι w j x y
  let h := (Mural.tensor fun _ : w.idx => m).matches_change
    w.leftRepr.symm w.rightRepr.symm
  rw [← Mural.ink_tensor]
  simpa using (h.symm.ink_iff j x y).symm

theorem matchesRepr (w : Duo X Y ι) :
    (b.mur w).Matches (Mural.tensor fun _ => m) (.refl _)
      w.leftRepr w.rightRepr := by
  refine .of_ink fun j x y => ?_
  rw [Mural.ink_tensor, b.ink]
  rfl

theorem pin (w : Duo X Y ι) (j : w.idx → J) :
    w.rightRepr.hom ∘ₒ (b.mur w).pin j =
      Hom.tensor (fun i => m.pin (j i)) ∘ₒ w.rightRepr.hom := by
  rw [← (b.matchesRepr w).pin_comm, Mural.pin_tensor]; rfl

theorem mur_duo (s : Shape ι) :
    b.mur (s.duo X Y) = Mural.tensor (fun _ : s.idx => m) :=
  (b.matchesRepr (s.duo X Y)).eq

theorem mur_of (ι : Type) [Fintype ι] [DecidableEq ι]
    (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    b.mur (.of X Y ι I) = Mural.tensor (fun _ : I => m) :=
  b.mur_duo _

theorem add (u v : Duo X Y ι) :
    (b.mur (u.add v)).Matches ((b.mur u).tens (b.mur v))
      (u.addCells v.toShape) (.refl _) (.refl _) := by
  refine .of_ink fun j x y => ?_
  rw [← ((b.matchesRepr u).tens (b.matchesRepr v)).ink_iff,
      ← (b.matchesRepr (u.add v)).ink_iff,
      ← (Mural.matches_tensorSum (fun _ => m) (u.addCells v.toShape)
          (fun _ => rfl)).ink_iff]
  simp only [Duo.add, Word.addRepr, Iso.trans_apply, Iso.apply_symm_apply]
  rfl

end OAI.NumberTheory.BSD.C11.Book
