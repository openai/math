module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sector


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P3.Stars CategoryTheory
universe v u

variable {ι : Type}

namespace Slice

/-- The tests selected by `p`, ordered as in `P3.Stars.Geometry`. -/
abbrev Test (p : Aster ι Unit → Prop) := Subtype p

namespace Test

variable {p : Aster ι Unit → Prop}

abbrev face (a : Test p) : Finset ι := a.1.face
abbrev center (a : Test p) : ι := a.1.root
abbrev wind (a : Test p) (i : ι) : Window := a.1.wind i ()
abbrev Leaf (a : Test p) (i : ι) : Prop := a.1.Leaf i

theorem mem (a : Test p) : a.center ∈ a.face := a.1.root_mem

/-- Window restriction at unchanged center, possibly adding leaves. -/
structure Restrict (a b : Test p) : Prop where
  sub : a.face ⊆ b.face
  center : a.center = b.center
  wind ⦃i⦄ : a.Leaf i → b.wind i ≤ a.wind i

theorem Restrict.le {a b : Test p} (h : a.Restrict b) : a ≤ b :=
  Aster.le_root h.sub h.center (fun _ hi _ => h.wind hi)

/-- Shrink at fixed face. -/
structure Shrink (a b : Test p) : Prop extends a.Restrict b where
  face : a.face = b.face

/-- Shrink which is unchanged at every point of the indicated sector. -/
structure Clip (a b : Test p) (s : Set (ι → ℝ)) : Prop extends a.Shrink b where
  sector : IsSector a.face s
  plateau : ∀ t ∈ s, ∀ i, a.Leaf i →
    b.wind i (t i - t a.center) = a.wind i (t i - t a.center)

section
variable [DecidableEq ι]

/-- b is obtained from a by inserting a leaf. -/
structure Graft (a b : Test p) (j : ι) : Prop where
  fresh : j ∉ a.face
  face : b.face = insert j a.face
  center : b.center = a.center
  wind ⦃i⦄ : a.Leaf i → b.wind i = a.wind i

theorem Graft.restrict {a b : Test p} {j : ι} (h : a.Graft b j) : a.Restrict b where
  sub := by rw [h.face]; exact Finset.subset_insert ..
  center := h.center.symm
  wind _ hi := (h.wind hi).le

theorem Graft.le {a b : Test p} {j : ι} (h : a.Graft b j) : a ≤ b := h.restrict.le

end

/-- Time tuples where all windows are positive. -/
def times (a : Test p) : Set (ι → ℝ) :=
  {t | ∀ i, a.Leaf i → 0 < a.wind i (t i - t a.center)}

variable {a b c : Test p}

lemma Restrict.refl (a : Test p) : a.Restrict a :=
  ⟨Finset.Subset.rfl, rfl, fun _ _ => le_rfl⟩

lemma Restrict.leaf (h : a.Restrict b) {i} (hi : a.Leaf i) : b.Leaf i :=
  ⟨h.sub hi.1, fun e => hi.2 (e.trans h.center.symm)⟩

lemma Restrict.trans (h : a.Restrict b) (k : b.Restrict c) : a.Restrict c :=
  ⟨h.sub.trans k.sub, h.center.trans k.center,
    fun _ hi => (k.wind (h.leaf hi)).trans (h.wind hi)⟩

lemma Shrink.refl (a : Test p) : a.Shrink a := ⟨.refl a, rfl⟩

lemma Shrink.trans (h : a.Shrink b) (k : b.Shrink c) : a.Shrink c :=
  ⟨h.toRestrict.trans k.toRestrict, h.face.trans k.face⟩

lemma Shrink.leaf_iff (h : a.Shrink b) (i) : a.Leaf i ↔ b.Leaf i := by
  change i ∈ a.face ∧ i ≠ a.center ↔ _
  rw [h.face,h.center]; rfl

variable {s : Set (ι → ℝ)}

lemma Clip.refl (a : Test p) (hs : IsSector a.face s) : a.Clip a s :=
  ⟨.refl a, hs, fun _ _ _ _ => rfl⟩

lemma Clip.trans (h : a.Clip b s) (k : b.Clip c s) : a.Clip c s := by
  refine ⟨h.toShrink.trans k.toShrink, h.sector, fun t ht i hi => ?_⟩
  rw [← h.plateau t ht i hi, h.center]
  exact k.plateau t ht i (h.leaf hi)

lemma Clip.sector' (h : a.Clip b s) : IsSector b.face s :=
  h.sector.mono h.sub

lemma Clip.mono (h : a.Clip b s) {t} (ht : IsSector a.face t) (sub : t ⊆ s) :
    a.Clip b t :=
  ⟨h.toShrink,ht,fun _ hx => h.plateau _ (sub hx)⟩

end Test

end Slice

open Slice

/-- Raw data for a system of tests with sectors and clip-inverses. -/
structure Slice (p : Aster ι Unit → Prop) (C : Type u) [Category.{v} C] where
  obj : Test p → C
  arr {a b : Test p} : a ≤ b → (obj a ⟶ obj b)
  /-- Values for invalid sectors irrelevant. -/
  cut (a : Test p) (s : Set (ι → ℝ)) : obj a ⟶ obj a
  inv {a b : Test p} {s} : a.Clip b s → (obj b ⟶ obj a)

namespace Slice

variable {p : Aster ι Unit → Prop} {C : Type u} [Category.{v} C]
variable (X : Slice p C)

/-- Functoriality, sector action, support, inverses.
No normalization of `inv` needed; if epic then it's already supported. -/
structure Laws [Preadditive C] : Prop where
  arr_refl (a : Test p) : X.arr (le_refl a) = 𝟙 _
  arr_trans {a b c : Test p} (h : a ≤ b) (k : b ≤ c) :
    X.arr (h.trans k) = X.arr h ≫ X.arr k
  cut_empty (a : Test p) : X.cut a ∅ = 0
  cut_univ (a : Test p) : X.cut a Set.univ = 𝟙 _
  cut_inter {a : Test p} {s t} (hs : IsSector a.face s) (ht : IsSector a.face t) :
    X.cut a (s ∩ t) = X.cut a s ≫ X.cut a t
  cut_compl {a : Test p} {s} (hs : IsSector a.face s) :
    X.cut a sᶜ = 𝟙 _ - X.cut a s
  support {a : Test p} {s} (hs : IsSector a.face s) (hd : Disjoint s a.times) : X.cut a s = 0
  arr_cut {a b : Test p} (h : a ≤ b) {s} (hs : IsSector a.face s) :
    X.arr h ≫ X.cut b s = X.cut a s ≫ X.arr h
  arr_inv {a b : Test p} {s} (h : a.Clip b s) :
    X.arr h.le ≫ X.inv h = X.cut a s
  inv_arr {a b : Test p} {s} (h : a.Clip b s) :
    X.inv h ≫ X.arr h.le = X.cut b s

attribute [reassoc] Laws.arr_cut Laws.arr_inv Laws.inv_arr

def Epic : Prop := ∀ ⦃a b : Test p⦄ (h : a.Shrink b), Epi (X.arr h.le)

/-- Strong epicity, for working before specialization. -/
def Split : Prop := ∀ ⦃a b : Test p⦄ (h : a.Shrink b), IsSplitEpi (X.arr h.le)

/-- Sector projections. -/
def Laws.proj [Preadditive C] {X : Slice p C} (h : X.Laws) (a : Test p) :
    SectorProj a.face (X.obj a) where
  cut := X.cut a
  empty := h.cut_empty a
  inter := h.cut_inter
  compl hs := by rw [h.cut_compl hs, h.cut_univ]
  univ := h.cut_univ a

/-- Maps commuting with all operations in the system. -/
@[ext] structure Hom (Y : Slice p C) where
  app (a : Test p) : X.obj a ⟶ Y.obj a
  arr {a b : Test p} (h : a ≤ b) :
    X.arr h ≫ app b = app a ≫ Y.arr h
  cut {a : Test p} {s} (hs : IsSector a.face s) :
    X.cut a s ≫ app a = app a ≫ Y.cut a s
  inv {a b : Test p} {s} (h : a.Clip b s) :
    X.inv h ≫ app a = app b ≫ Y.inv h

attribute [reassoc] Hom.arr Hom.cut Hom.inv

instance : Category (Slice p C) where
  Hom := Hom
  id X := {
    app _ := 𝟙 _
    arr := by intros; simp
    cut := by intros; simp
    inv := by intros; simp
  }
  comp f g := {
    app a := f.app a ≫ g.app a
    arr h := by rw [f.arr_assoc, g.arr, Category.assoc]
    cut h := by rw [f.cut_assoc h, g.cut h, Category.assoc]
    inv h := by rw [f.inv_assoc, g.inv, Category.assoc]
  }
  id_comp f := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id f := Hom.ext (funext fun _ => Category.comp_id _)
  assoc f g h := Hom.ext (funext fun _ => Category.assoc _ _ _)

@[simp] theorem id_app (a : Test p) :
    (𝟙 X : X ⟶ X).app a = 𝟙 (X.obj a) := rfl

variable {X} {Y Z : Slice p C}

@[simp] theorem comp_app (f : X ⟶ Y) (g : Y ⟶ Z) (a : Test p) :
    (f ≫ g).app a = f.app a ≫ g.app a := rfl

@[ext] theorem hom_ext {f g : X ⟶ Y} (e : ∀ a, f.app a = g.app a) : f = g :=
  Hom.ext (funext e)

/-- Image under a functor. -/
@[instance_reducible]
def map (X : Slice p C) {D : Type*} [Category* D] (H : C ⥤ D) : Slice p D where
  obj a := H.obj (X.obj a)
  arr h := H.map (X.arr h)
  cut a s := H.map (X.cut a s)
  inv h := H.map (X.inv h)

lemma Split.epic (h : X.Split) : X.Epic := by
  intro _ _ e
  have := h e
  infer_instance

end Slice
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
