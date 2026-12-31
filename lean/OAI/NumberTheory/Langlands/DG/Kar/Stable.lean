module

public import OAI.NumberTheory.Langlands.DG.Kar.Completion.Basic
public import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
public import OAI.NumberTheory.Langlands.TriCat.StableOrth

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Kar

open CategoryTheory Limits


def closure {C : Type*} [Category* C] (p : C → Prop) (X : C) : Prop :=
  ∃ Y, Nonempty (Retract X Y) ∧ p Y

lemma mem {C : Type*} [Category* C] {p : C → Prop} {X} (h : p X) :
    closure p X :=
  ⟨_,⟨.refl _⟩,h⟩

section
variable {C : TriCat} {X Y Z : C}

lemma right (t : C.ext X Y Z) {Z'} (r : Retract Z Z') :
    ∃ Y', Nonempty (Retract Y Y') ∧ C.ext X Y' Z' := by
  obtain ⟨f,g,t⟩ := t
  obtain ⟨W,w,j⟩ := C.cone r.r
  obtain ⟨Y',_,k⟩ := C.fiber (g ≫ w)
  obtain ⟨i,e⟩ := k.zero_iff.2.mp (by
    rw [j.zero_iff.2.mpr ⟨_,r.retract⟩,comp_zero])
  exact ⟨_,⟨⟨i,_,e⟩⟩,t.coct_ext j k⟩

lemma left (t : C.ext X Y Z) {X'} (r : Retract X X') :
    ∃ Y', Nonempty (Retract Y Y') ∧ C.ext X' Y' Z := by
  obtain ⟨⟨Y'⟩, ⟨s⟩, _, _, h⟩ := right t.op r.op
  exact ⟨Y',⟨⟨s.r.unop,s.i.unop,congrArg Quiver.Hom.unop s.retract⟩⟩,_,_,h⟩


lemma mid {p} (s : C.Stable p) (t : C.ext X Y Z)
    (x : closure p X) (z : closure p Z) : closure p Y := by
  obtain ⟨_,⟨r⟩,x⟩ := x
  obtain ⟨_,⟨r'⟩,z⟩ := z
  obtain ⟨_,⟨u⟩,t⟩ := left t r
  obtain ⟨_,⟨v⟩,t⟩ := right t r'
  exact ⟨_,⟨u.trans v⟩,s.mid t x z⟩
end

variable {C : DGCat} [Stable C] {p : C.Obj → Prop}

lemma shift (s : C.triCat.Stable p) {X} (x : closure p X) (n) :
    closure p (C.shift X n).obj := by
  obtain ⟨Y,⟨r⟩,y⟩ := x
  exact ⟨_,⟨r.map (C.shiftF n).h⟩,((C.shift Y n).stable_iff s).mpr y⟩

lemma stable (s : C.triCat.Stable p) : C.triCat.Stable (closure p) where
  zero := mem s.zero
  mid := mid s
  right t x y := mid s (t.rot (C.shift _ 1).susp) y (shift s x 1)
  left {X Y Z} t y z :=
    mid s (t.rot' (((C.shift Z (-1)).symm.cast (by decide)).susp)) (shift s z (-1)) y


end Kar
end OAI.NumberTheory.Langlands.DG
