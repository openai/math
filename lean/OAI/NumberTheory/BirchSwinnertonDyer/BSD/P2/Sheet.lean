module

public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.CategoryTheory.Category.Preorder

/-! Systems of inclusions with a meet law. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open CategoryTheory CategoryTheory.Limits

universe v u

/-- A diagram of objects with functorial inclusions, indexed by a meet-semilattice,
such that meets compute intersections in any common enlargement.
We name the inclusions `S.incl h` and the corresponding subobjects `S.cut h`.

We write `S.toFunctor` for the diagram when passing to general constructions,
e.g. natural transformations `S.toFunctor ⟶ T.toFunctor`.
-/
structure Sheet (I : Type*) [SemilatticeInf I] (C : Type u) [Category.{v} C] [Abelian C]
    extends I ⥤ C where
  mono {i j : I} (f : i ⟶ j) : Mono (toFunctor.map f)
  inf_cut {i j k : I} (h : i ≤ k) (h' : j ≤ k) :
    imageSubobject (toFunctor.map (homOfLE h)) ⊓ imageSubobject (toFunctor.map (homOfLE h')) =
    imageSubobject (toFunctor.map (homOfLE (inf_le_of_left_le h : i ⊓ j ≤ k)))

namespace Sheet

variable {I : Type*} [SemilatticeInf I] {C : Type u} [Category.{v} C] [Abelian C]
variable (S : Sheet I C)
variable {i j k : I}

attribute [instance] mono

/-- Inclusion for increasing the index. -/
def incl (h : i ≤ j) : S.obj i ⟶ S.obj j := S.map (homOfLE h)

lemma incl_def (h : i ≤ j) : S.incl h = S.map (homOfLE h) := rfl

instance (h : i ≤ j) : Mono (S.incl h) := S.mono _

@[simp] lemma incl_refl (i : I) : S.incl (le_refl i) = 𝟙 _ := S.map_id i

@[reassoc (attr := simp)]
lemma incl_trans (h : i ≤ j) (h' : j ≤ k) :
    S.incl h ≫ S.incl h' = S.incl (h.trans h') := (S.map_comp _ _).symm

/-- The smaller object inside the larger one. -/
def cut (h : i ≤ j) : Subobject (S.obj j) := imageSubobject (S.incl h)

lemma cut_eq_image (h : i ≤ j) : S.cut h = imageSubobject (S.incl h) := rfl

lemma cut_eq_mk (h : i ≤ j) : S.cut h = Subobject.mk (S.incl h) :=
  imageSubobject_mono _

@[simp] lemma cut_refl (i : I) : S.cut (le_refl i) = ⊤ := by
  simp [cut_eq_mk]; rfl

lemma cut_mono (h : i ≤ j) (h' : j ≤ k) : S.cut (h.trans h') ≤ S.cut h' := by
  rw [cut_eq_image, cut_eq_image, ← incl_trans S h h']; apply imageSubobject_comp_le

lemma meet (h : i ≤ k) (h' : j ≤ k) :
    S.cut h ⊓ S.cut h' = S.cut (inf_le_of_left_le h : i ⊓ j ≤ k) :=
  S.inf_cut h h'

lemma cut_congr (h : i ≤ k) (h' : j ≤ k) (e : i = j) : S.cut h = S.cut h' := by
  subst j; rfl

variable {J : Type*} [SemilatticeInf J] (f : J → I)
variable (hf : ∀ a b, f (a ⊓ b) = f a ⊓ f b)

/-- Restrict along a map preserving meets. -/
def reindex (hf : ∀ a b, f (a ⊓ b) = f a ⊓ f b) : Sheet J C where
  toFunctor := (Monotone.of_map_inf hf).functor ⋙ S.toFunctor
  mono _ := S.mono _
  inf_cut {i j _} h h' :=
    let hm := Monotone.of_map_inf hf
    (S.meet (hm h) (hm h')).trans
      (S.cut_congr _ (hm (inf_le_of_left_le h)) (hf i j).symm)

lemma reindex_obj (a : J) : (S.reindex f hf).obj a = S.obj (f a) := rfl

lemma reindex_incl {a b : J} (h : a ≤ b) :
    (S.reindex f hf).incl h = S.incl (Monotone.of_map_inf hf h) := rfl

lemma reindex_cut {a b : J} (h : a ≤ b) :
    (S.reindex f hf).cut h = S.cut (Monotone.of_map_inf hf h) := rfl

end Sheet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
