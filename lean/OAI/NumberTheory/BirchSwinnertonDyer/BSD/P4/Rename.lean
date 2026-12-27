module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SliceCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.RenameFun
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RectSector

/-!
# Slice on relabeled tests

Pull back along an embedding of axes compatible with admissibility of
stars. For face limits see `RenameFace`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P3.Stars CategoryTheory

section

variable {ι κ : Type*} {I : Finset ι}

/-- Relabel a sector. -/
def renameSector (e : ι → κ) (s : Set (ι → ℝ)) : Set (κ → ℝ) :=
  {t | t ∘ e ∈ s}

lemma IsSector.rename {s} (hs : IsSector I s) (e : ι ↪ κ) :
    IsSector (I.map e) (renameSector e s) := by
  induction hs with
  | le hi hj a =>
    exact .le (Finset.mem_map_of_mem _ hi) (Finset.mem_map_of_mem _ hj) a
  | empty => exact IsSector.empty
  | inter _ _ ih ik => exact ih.inter ik
  | compl _ ih => exact ih.compl

lemma RectSector.rename {s} (hs : RectSector I s) (e : ι ↪ κ) :
    RectSector (I.map e) (renameSector e s) := by
  obtain ⟨f,h,rfl⟩ := hs
  unfold renameSector
  simp only [_root_.Set.mem_ofPred_eq,Function.comp_apply]
  simp_rw [_root_.Set.ofPred_forall]
  exact .biInter fun i hi => .biInter fun j hj =>
    .wall (Finset.mem_map_of_mem _ hi) (Finset.mem_map_of_mem _ hj) (h i j)

end

namespace Slice

variable {ι κ : Type} {p : Aster ι Unit → Prop} {q : Aster κ Unit → Prop}

namespace Test

/-- The same test with axes relabeled along `R.e`. -/
@[instance_reducible]
def rename (a : Test p) (R : Renaming p q) : Test q := R.star a

variable (R : Renaming p q) {a b : Test p} {i : ι}

@[simp] lemma face_rename (a : Test p) : (a.rename R).face = a.face.map R.e := rfl
@[simp] lemma center_rename (a : Test p) : (a.rename R).center = R.e a.center := rfl
@[simp] lemma wind_rename (a : Test p) (i) :
    (a.rename R).wind (R.e i) = a.wind i :=
  congrFun (a.val.rename_wind R.e i) ()
@[simp] lemma leaf_rename (a : Test p) (i) :
    (a.rename R).Leaf (R.e i) ↔ a.Leaf i := a.val.rename_leaf R.e i
lemma exists_of_leaf_rename {j} (h : (a.rename R).Leaf j) :
    ∃ i, a.Leaf i ∧ R.e i = j :=
  a.val.exists_of_rename_leaf R.e h

@[simp] lemma times_rename (a : Test p) :
    (a.rename R).times = renameSector R.e a.times := by
  ext t
  exact a.val.rename_positive R.e t (fun _ => ())

@[simp] lemma rename_le_rename : a.rename R ≤ b.rename R ↔ a ≤ b :=
  R.star_le_star

lemma rename_mono : Monotone (fun a => Test.rename a R) := R.monotone

lemma Restrict.rename (h : a.Restrict b) : (a.rename R).Restrict (b.rename R) where
  sub := Finset.map_subset_map.mpr h.sub
  center := congrArg R.e h.center
  wind j hj := by
    obtain ⟨i,hi,rfl⟩ := exists_of_leaf_rename R hj
    rw [wind_rename,wind_rename]
    exact h.wind hi

lemma Shrink.rename (h : a.Shrink b) : (a.rename R).Shrink (b.rename R) where
  toRestrict := h.toRestrict.rename R
  face := congrArg (Finset.map R.e) h.face

lemma Clip.rename {s} (h : a.Clip b s) :
    (a.rename R).Clip (b.rename R) (renameSector R.e s) where
  toShrink := h.toShrink.rename R
  sector := h.sector.rename R.e
  plateau t ht j hj := by
    obtain ⟨i,hi,rfl⟩ := exists_of_leaf_rename R hj
    rw [wind_rename,wind_rename]
    exact h.plateau (t ∘ R.e) ht i hi

lemma Graft.rename [DecidableEq ι] [DecidableEq κ] (h : a.Graft b i) :
    (a.rename R).Graft (b.rename R) (R.e i) where
  fresh := by simpa using h.fresh
  face := by rw [face_rename,face_rename,h.face,Finset.map_insert]
  center := congrArg R.e h.center
  wind j hj := by
    obtain ⟨k,hk,rfl⟩ := exists_of_leaf_rename R hj
    rw [wind_rename,wind_rename]
    exact h.wind hk

end Test

variable {C : Type*} [Category* C] {X Y : Slice q C}

/-- Restrict along relabeled tests. -/
@[instance_reducible]
def rename (X : Slice q C) (R : Renaming p q) : Slice p C where
  obj a := X.obj (a.rename R)
  arr h := X.arr (Test.rename_mono R h)
  cut a s := X.cut (a.rename R) (renameSector R.e s)
  inv h := X.inv (h.rename R)

def Hom.rename (f : X ⟶ Y) (R : Renaming p q) : X.rename R ⟶ Y.rename R where
  app a := f.app (a.rename R)
  arr h := f.arr (Test.rename_mono R h)
  cut hs := f.cut (hs.rename R.e)
  inv h := f.inv (h.rename R)

lemma Epic.rename (h : X.Epic) (R : Renaming p q) : (X.rename R).Epic :=
  fun _ _ e => h (e.rename R)

lemma Split.rename (h : X.Split) (R : Renaming p q) : (X.rename R).Split :=
  fun _ _ e => h (e.rename R)

lemma Laws.rename [Preadditive C] (l : X.Laws) (R : Renaming p q) :
    (X.rename R).Laws where
  arr_refl _ := l.arr_refl _
  arr_trans h k := l.arr_trans (Test.rename_mono R h) (Test.rename_mono R k)
  cut_empty _ := l.cut_empty _
  cut_univ _ := l.cut_univ _
  cut_inter hs ht := l.cut_inter (hs.rename R.e) (ht.rename R.e)
  cut_compl hs := l.cut_compl (hs.rename R.e)
  support {a} _ hs hd := l.support (a := a.rename R) (hs.rename R.e) (by
    rw [Test.times_rename]
    exact Set.disjoint_left.mpr fun t ht ht' => Set.disjoint_left.mp hd ht ht')
  arr_cut h _ hs := l.arr_cut (Test.rename_mono R h) (hs.rename R.e)
  arr_inv h := l.arr_inv (h.rename R)
  inv_arr h := l.inv_arr (h.rename R)

end Slice
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
