module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Display
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Defs

/-!
# Comparing displays via PP map

-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

namespace Seed.Display

universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}
  {C D : Sheet} (F : Display s C)
  (G : Display s D)

/-- The PP map carries one display to the other. -/
structure Relates (H : C.Map D) [H.PP] : Prop where
  ob (A) : H.ob (F.obj A) = G.obj A
  arr {A B} (f : Hom A B) : H.arr (F.arr f) = G.arr f
  cut {A} (u : Cut A) : H.cut (F.cut u) = G.cut u

variable {F G} {H : C.Map D} [H.PP]

theorem Relates.ob_zero (h : F.Relates G H) {Z} (f : F.obj Z = 0) (g : G.obj Z = 0) :
    H.ob 0 = 0 := by rw [← f, h.ob, g]

theorem Relates.strictAdd (h : F.Relates G H) (f : F.Simulation) (g : G.Strict)
    (z : H.ob 0 = 0) : H.StrictAdd where
  zero := z
  fst X Y _ _ := by
    obtain ⟨A,rfl⟩ := f.obj_bij.2 X
    obtain ⟨B,rfl⟩ := f.obj_bij.2 Y
    rw [← f.arr_fst, h.arr, g.arr_fst, h.ob, h.ob]
  snd X Y _ _ := by
    obtain ⟨A,rfl⟩ := f.obj_bij.2 X
    obtain ⟨B,rfl⟩ := f.obj_bij.2 Y
    rw [← f.arr_snd, h.arr, g.arr_snd, h.ob, h.ob]

theorem Relates.embeds (h : F.Relates G H) (f : F.Simulation) (g : G.ExactCopy) :
    H.Embeds where
  le_of {X} _ _ _ hu hv := by
    obtain ⟨A,rfl⟩ := f.obj_bij.2 X
    obtain ⟨u,rfl⟩ := f.cut_surj hu
    obtain ⟨v,rfl⟩ := f.cut_surj hv
    rw [h.cut, h.cut, g.cut_le, f.cut_le]
    exact id
  cut_surj X _ V hv := by
    obtain ⟨A,rfl⟩ := f.obj_bij.2 X
    rw [h.ob] at hv
    obtain ⟨v,rfl⟩ := g.cut_surj hv
    refine ⟨_, ?_, h.cut v⟩
    rw [← F.cut_top, f.cut_le]
    exact le_top

end Seed.Display

end OAI.NumberTheory.BSD.RADCOM.Builder
