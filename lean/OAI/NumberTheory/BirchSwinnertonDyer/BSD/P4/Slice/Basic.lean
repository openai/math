module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SliceCore
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Basic laws of slices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice

open P3.Stars CategoryTheory Limits
universe v u

variable {ι : Type} {p : Aster ι Unit → Prop}
variable {C : Type u} [Category.{v} C]

variable {X Y : Slice p C}

section map

variable {D : Type*} [Category* D] (H : C ⥤ D)

def Hom.map (f : X ⟶ Y) : X.map H ⟶ Y.map H where
  app a := H.map (f.app a)
  arr h := by dsimp [Slice.map]; rw [← H.map_comp, f.arr, H.map_comp]
  cut hs := by dsimp [Slice.map]; rw [← H.map_comp, f.cut hs, H.map_comp]
  inv h := by dsimp [Slice.map]; rw [← H.map_comp, f.inv, H.map_comp]

theorem Laws.map [Preadditive C] [Preadditive D] [H.Additive]
    (l : X.Laws) : (X.map H).Laws where
  arr_refl _ := by dsimp [Slice.map]; rw [l.arr_refl, H.map_id]
  arr_trans h k := by dsimp [Slice.map]; rw [l.arr_trans h k, H.map_comp]
  cut_empty _ := by dsimp [Slice.map]; rw [l.cut_empty, H.map_zero]
  cut_univ _ := by dsimp [Slice.map]; rw [l.cut_univ, H.map_id]
  cut_inter hs ht := by dsimp [Slice.map]; rw [l.cut_inter hs ht, H.map_comp]
  cut_compl hs := by dsimp [Slice.map]; rw [l.cut_compl hs, H.map_sub, H.map_id]
  support hs hd := by dsimp [Slice.map]; rw [l.support hs hd, H.map_zero]
  arr_cut h _ hs := by dsimp [Slice.map]; rw [← H.map_comp, l.arr_cut _ hs, H.map_comp]
  arr_inv h := by dsimp [Slice.map]; rw [← H.map_comp, l.arr_inv]
  inv_arr h := by dsimp [Slice.map]; rw [← H.map_comp, l.inv_arr]

theorem Split.map (l : X.Split) : (X.map H).Split := by
  intro a b h
  have := l h
  change IsSplitEpi (H.map (X.arr h.le))
  infer_instance

/-- Change of category by `H`. -/
def mapFunctor : Slice p C ⥤ Slice p D where
  obj X := X.map H
  map f := f.map H
  map_id _ := hom_ext (fun _ => H.map_id _)
  map_comp _ _ := hom_ext (fun _ => H.map_comp ..)

/-- Comparison induced by a natural transformation. -/
def comparison (X : Slice p C) {H K : C ⥤ D} (η : H ⟶ K) : X.map H ⟶ X.map K where
  app a := η.app (X.obj a)
  arr h := η.naturality (X.arr h)
  cut _ := η.naturality _
  inv h := η.naturality (X.inv h)

end map

section restrict

variable {q : Aster ι Unit → Prop}

/-- Same test, in a wider domain. -/
@[instance_reducible]
def Test.incl (h : q ≤ p) (a : Test q) : Test p := ⟨a.1, h _ a.2⟩

namespace Test

variable (h : q ≤ p) {a b : Test q} {s : Set (ι → ℝ)}

lemma Restrict.incl (r : a.Restrict b) : (a.incl h).Restrict (b.incl h) :=
  ⟨r.sub,r.center,r.wind⟩

lemma Shrink.incl (r : a.Shrink b) : (a.incl h).Shrink (b.incl h) :=
  ⟨r.toRestrict.incl h,r.face⟩

lemma Clip.incl (r : a.Clip b s) : (a.incl h).Clip (b.incl h) s :=
  ⟨r.toShrink.incl h,r.sector,r.plateau⟩

lemma Graft.incl [DecidableEq ι] {i} (r : a.Graft b i) :
    (a.incl h).Graft (b.incl h) i :=
  ⟨r.fresh,r.face,r.center,r.wind⟩

end Test

/-- Restrict to a smaller domain. -/
@[instance_reducible]
def restrict (X : Slice p C) (h : q ≤ p) : Slice q C where
  obj a := X.obj (a.incl h)
  arr r := X.arr r
  cut a := X.cut (a.incl h)
  inv r := X.inv (r.incl h)

def Hom.restrict (f : X ⟶ Y) (h : q ≤ p) : X.restrict h ⟶ Y.restrict h where
  app a := f.app (a.incl h)
  arr r := f.arr r
  cut r := f.cut r
  inv r := f.inv (r.incl h)

lemma Epic.restrict (e : X.Epic) (h : q ≤ p) : (X.restrict h).Epic := fun _ _ r => e (r.incl h)

lemma Split.restrict (e : X.Split) (h : q ≤ p) : (X.restrict h).Split := fun _ _ r => e (r.incl h)

lemma Laws.restrict [Preadditive C] (l : X.Laws) (h : q ≤ p) : (X.restrict h).Laws where
  arr_refl a := l.arr_refl (a.incl h)
  arr_trans f g := l.arr_trans f g
  cut_empty a := l.cut_empty (a.incl h)
  cut_univ a := l.cut_univ (a.incl h)
  cut_inter f g := l.cut_inter f g
  cut_compl f := l.cut_compl f
  support f g := l.support f g
  arr_cut r _ f := l.arr_cut r f
  arr_inv r := l.arr_inv (r.incl h)
  inv_arr r := l.inv_arr (r.incl h)

end restrict

variable [Preadditive C]
variable {a b c : Test p} {s t : Set (ι → ℝ)} {Z : C}

namespace Laws

variable (l : X.Laws)
include l

@[reassoc]
lemma arr_arr (h : a ≤ b) (k : b ≤ c) :
    X.arr h ≫ X.arr k = X.arr (h.trans k) := (l.arr_trans h k).symm

@[reassoc]
lemma cut_arr (h : a ≤ b) (hs : IsSector a.face s) :
    X.cut a s ≫ X.arr h = X.arr h ≫ X.cut b s := (l.arr_cut h hs).symm

@[reassoc]
lemma cut_idem (hs : IsSector a.face s) :
    X.cut a s ≫ X.cut a s = X.cut a s := (l.proj a).idem hs

@[reassoc]
lemma cut_comm (hs : IsSector a.face s) (ht : IsSector a.face t) :
    X.cut a s ≫ X.cut a t = X.cut a t ≫ X.cut a s := (l.proj a).commute hs ht

lemma supported (a : Test p) : (l.proj a).SupportedOn a.times :=
  fun _ hs hd => l.support hs hd

lemma cut_congr (hs : IsSector a.face s) (ht : IsSector a.face t)
    (h : ∀ x ∈ a.times, x ∈ s ↔ x ∈ t) :
    X.cut a s = X.cut a t :=
  (l.supported a).congr hs ht h

lemma cut_eq_id (hs : IsSector a.face s) (h : a.times ⊆ s) : X.cut a s = 𝟙 _ :=
  ((l.supported a).cover hs h).trans (l.cut_univ a)

lemma isZero (he : a.times = ∅) : IsZero (X.obj a) :=
  (IsZero.iff_id_eq_zero _).mpr ((l.cut_eq_id .empty he.le).symm.trans (l.cut_empty a))

/-- Equality into a test can be checked on complementary cuts. -/
lemma cut_ext (hs : IsSector a.face s) {x y : Z ⟶ X.obj a}
    (h : x ≫ X.cut a s = y ≫ X.cut a s) (k : x ≫ X.cut a sᶜ = y ≫ X.cut a sᶜ) :
    x = y := by
  simpa [l.cut_compl hs, h] using k

/-- Equality supported on a cut can be checked after any clip. -/
lemma arr_ext (h : a.Clip b s) {x y : Z ⟶ X.obj a}
    (hx : x ≫ X.cut a s = x) (hy : y ≫ X.cut a s = y)
    (hxy : x ≫ X.arr h.le = y ≫ X.arr h.le) :
    x = y := by
  rw [← hx, ← hy, ← l.arr_inv h, ← Category.assoc, hxy, Category.assoc]

lemma cut_eq_of_arr (h : a.Clip b s) {x y : Z ⟶ X.obj a}
    (hxy : x ≫ X.arr h.le ≫ X.cut b s = y ≫ X.arr h.le ≫ X.cut b s) :
    x ≫ X.cut a s = y ≫ X.cut a s := by
  apply l.arr_ext h <;> rw [Category.assoc]
  · rw [l.cut_idem h.sector]
  · rw [l.cut_idem h.sector]
  · rw [Category.assoc, l.cut_arr h.le h.sector, hxy]

@[reassoc]
lemma inv_sector (h : a.Clip b s) :
    X.inv h ≫ X.cut a s = X.cut b s ≫ X.inv h := by
  rw [← l.arr_inv h, l.inv_arr_assoc]

section epic
variable (e : X.Epic)
include e

@[reassoc]
lemma inv_cut (h : a.Clip b s) (ht : IsSector a.face t) :
    X.inv h ≫ X.cut a t = X.cut b t ≫ X.inv h := by
  have := e h.toShrink
  rw [← cancel_epi (X.arr h.le), l.arr_inv_assoc, l.arr_cut_assoc h.le ht,
    l.arr_inv, l.cut_comm h.sector ht]

@[reassoc]
lemma inv_cut_self (h : a.Clip b s) : X.inv h ≫ X.cut a s = X.inv h := by
  have := e h.toShrink
  rw [← cancel_epi (X.arr h.le), l.arr_inv_assoc, l.arr_inv, l.cut_idem h.sector]

@[reassoc]
lemma cut_inv_self (h : a.Clip b s) : X.cut b s ≫ X.inv h = X.inv h := by
  rw [← l.inv_sector, l.inv_cut_self e]

@[reassoc]
lemma inv_inv (h : a.Clip b s) (k : b.Clip c s) :
    X.inv k ≫ X.inv h = X.inv (h.trans k) := by
  have := e (h.trans k).toShrink
  rw [← cancel_epi (X.arr (h.trans k).le), l.arr_inv, l.arr_trans h.le k.le,
    Category.assoc, l.arr_inv_assoc, l.cut_inv_self e, l.arr_inv]

@[reassoc]
lemma inv_mono (h : a.Clip b s) (ht : IsSector a.face t) (sub : t ⊆ s) :
    X.inv h ≫ X.cut a t = X.inv (h.mono ht sub) := by
  have := e h.toShrink
  rw [← cancel_epi (X.arr h.le), l.arr_inv_assoc, l.arr_inv (h.mono ht sub)]
  exact (l.proj a).comp_of_superset ht h.sector sub

@[reassoc]
lemma inv_arr_square {d} (h : a.Clip b s) (k : c.Clip d s) (f : a ≤ c) (g : b ≤ d) :
    X.inv h ≫ X.arr f = X.arr g ≫ X.inv k := by
  have := e h.toShrink
  rw [← cancel_epi (X.arr h.le), l.arr_inv_assoc, l.arr_arr_assoc,
    l.arr_trans f k.le, Category.assoc, l.arr_inv, l.cut_arr f h.sector]

/-- Inverse commutation follows from commuting with the arrow and cut,
with no condition on `Y` beyond the `arr_inv` law. -/
@[reassoc]
lemma inv_square (ly : Y.Laws) (h : a.Clip b s)
    {f : X.obj a ⟶ Y.obj a} {g : X.obj b ⟶ Y.obj b}
    (arr : X.arr h.le ≫ g = f ≫ Y.arr h.le)
    (cut : X.cut a s ≫ f = f ≫ Y.cut a s) :
    X.inv h ≫ f = g ≫ Y.inv h := by
  have := e h.toShrink
  rw [← cancel_epi (X.arr h.le), l.arr_inv_assoc, cut, ← Category.assoc (X.arr h.le),
    arr, Category.assoc, ly.arr_inv]

end epic
end Laws

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice
