module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PondCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rename

/-!
# Changing base in pond systems
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P3.Stars CategoryTheory Slice

variable {ι κ M : Type} [DecidableEq ι] [DecidableEq κ]
variable {W : M → Window} {p : Aster ι Unit → Prop}
variable {C : Type*} [Category* C]

section Rename

variable {q : Aster κ Unit → Prop}

lemma Slice.Test.Cover.rename (R : Renaming p q) {a b : Test p} {j r w}
    (h : a.Cover b j r w) :
    (a.rename R).Cover (b.rename R) (R.e j) (R.e r) w where
  toGraft := h.toGraft.rename R
  attach := Finset.mem_map_of_mem _ h.attach
  atCenter eq := by rw [wind_rename]; exact h.atCenter (R.e.injective eq)
  atLeaf ne := by
    rw [wind_rename, wind_rename]
    exact h.atLeaf (fun eq => ne (congrArg R.e eq))

namespace Pond
variable {X Y : Pond q W C}

@[instance_reducible] def rename (X : Pond q W C) (R : Renaming p q) :
    Pond p W C where
  toSlice := X.toSlice.rename R
  remove m _ _ _ _ h := X.remove m (h.rename R)

def Step.rename (R : Renaming p q) {a b} :
    Step p W a b → Step q W (a.rename R) (b.rename R)
  | .arr h => .arr (Test.rename_mono R h)
  | .cut _ h => .cut _ (h.rename R.e)
  | .inv _ h => .inv _ (h.rename R)
  | .remove m _ _ h => .remove m _ _ (h.rename R)


lemma rename_step (X : Pond q W C) (R : Renaming p q) {a b} (e : Step p W a b) :
    (X.rename R).step e = X.step (e.rename R) := by cases e <;> rfl

@[instance_reducible] def Hom.rename (f : X ⟶ Y) (R : Renaming p q) :
    X.rename R ⟶ Y.rename R where
  app a := f.app (a.rename R)
  naturality e := by rw [rename_step, rename_step]; exact f.naturality _

lemma Laws.rename [Preadditive C] (l : X.Laws) (R : Renaming p q) :
    (X.rename R).Laws where
  toLaws := l.toLaws.rename R
  section_remove m _ _ _ _ h := l.section_remove m (h.rename R)
  remove_arr m _ _ _ _ _ _ h h' f g :=
    l.remove_arr m (h.rename R) (h'.rename R) (Test.rename_mono R f) (Test.rename_mono R g)
  remove_cut m _ _ _ _ h _ hs := l.remove_cut m (h.rename R) (hs.rename R.e)
  remove_comm m n _ _ _ _ _ _ _ _ h h' g g' :=
    l.remove_comm m n (h.rename R) (h'.rename R) (g.rename R) (g'.rename R)

end Pond
end Rename


section Restrict
variable {q : Aster ι Unit → Prop}

lemma Slice.Test.Cover.incl (R : p ≤ q) {a b : Test p} {j r w}
    (h : a.Cover b j r w) :
    (a.incl R).Cover (b.incl R) j r w :=
  ⟨h.toGraft.incl _,h.attach,h.atCenter,h.atLeaf⟩

omit [DecidableEq ι] in
lemma pond_incl_mono (R : p ≤ q) :
    Monotone (fun a => Test.incl R a) := fun _ _ h => h

namespace Pond

variable {X Y : Pond q W C}

@[instance_reducible] def restrict (X : Pond q W C) (R : p ≤ q) :
    Pond p W C where
  toSlice := X.toSlice.restrict R
  remove m _ _ _ _ h := X.remove m (h.incl R)

def Step.restrict (R : p ≤ q) {a b} :
    Step p W a b → Step q W (a.incl R) (b.incl R)
  | .arr h => .arr (pond_incl_mono R h)
  | .cut _ h => .cut _ h
  | .inv _ h => .inv _ (h.incl R)
  | .remove m _ _ h => .remove m _ _ (h.incl R)

lemma restrict_step (X : Pond q W C) (R : p ≤ q) {a b} (e : Step p W a b) :
    (X.restrict R).step e = X.step (e.restrict R) := by cases e <;> rfl

@[instance_reducible] def Hom.restrict (f : X ⟶ Y) (R : p ≤ q) :
    X.restrict R ⟶ Y.restrict R where
  app a := f.app (a.incl R)
  naturality e := by rw [restrict_step, restrict_step]; exact f.naturality _

lemma Laws.restrict [Preadditive C] (l : X.Laws) (R : p ≤ q) :
    (X.restrict R).Laws where
  toLaws := l.toLaws.restrict R
  section_remove m _ _ _ _ h := l.section_remove m (h.incl R)
  remove_arr m _ _ _ _ _ _ h h' f g :=
    l.remove_arr m (h.incl R) (h'.incl R) (pond_incl_mono R f) (pond_incl_mono R g)
  remove_cut m _ _ _ _ h _ hs := l.remove_cut m (h.incl R) hs
  remove_comm m n _ _ _ _ _ _ _ _ h h' g g' :=
    l.remove_comm m n (h.incl R) (h'.incl R) (g.incl R) (g'.incl R)

end Pond
end Restrict


namespace Pond

variable {X Y : Pond p W C}

section Relabel
variable {N : Type}

/-- Change the removal labels. -/
@[instance_reducible] def relabel (X : Pond p W C) (s : N → M) :
    Pond p (W ∘ s) C where
  toSlice := X.toSlice
  remove n := @X.remove (s n)

def Step.relabel (s : N → M) {a b} : Step p (W ∘ s) a b → Step p W a b
  | .arr h => .arr h
  | .cut _ h => .cut _ h
  | .inv _ h => .inv _ h
  | .remove m _ _ h => .remove (s m) _ _ h

lemma relabel_step (X : Pond p W C) (s : N → M) {a b} (e : Step p (W ∘ s) a b) :
    (X.relabel s).step e = X.step (e.relabel s) := by cases e <;> rfl

@[instance_reducible] def Hom.relabel (f : X ⟶ Y) (s : N → M) :
    X.relabel s ⟶ Y.relabel s where
  app := f.app
  naturality e := by rw [relabel_step, relabel_step]; exact f.naturality _

lemma Laws.relabel [Preadditive C] (l : X.Laws) (s : N → M) :
    (X.relabel s).Laws where
  toLaws := l.toLaws
  section_remove m := @l.section_remove (s m)
  remove_arr m := @l.remove_arr (s m)
  remove_cut m := @l.remove_cut (s m)
  remove_comm m n := @l.remove_comm (s m) (s n)

end Relabel

variable {D : Type*} [Category* D]
variable [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]

lemma Laws.map (l : X.Laws) :
    (X.map F).Laws where
  toLaws := l.toLaws.map F
  section_remove m _ _ _ _ h := by
    dsimp only [Pond.map, Slice.map]
    rw [← F.map_comp, l.section_remove, F.map_id]
  remove_arr m _ _ _ _ _ _ h h' f g := by
    dsimp only [Pond.map, Slice.map]
    rw [← F.map_comp, ← F.map_comp, l.remove_arr m h h' f g]
  remove_cut m _ _ _ _ h _ hs := by
    dsimp only [Pond.map, Slice.map]
    rw [← F.map_comp, ← F.map_comp, l.remove_cut m h hs]
  remove_comm m n _ _ _ _ _ _ _ _ h h' g g' := by
    dsimp only [Pond.map, Slice.map]
    rw [← F.map_comp, ← F.map_comp, l.remove_comm m n h h' g g']

end Pond
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
