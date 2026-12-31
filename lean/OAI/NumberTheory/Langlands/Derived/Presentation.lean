module

public import OAI.NumberTheory.Langlands.TriCat.Thick
public import OAI.NumberTheory.Langlands.TriCat.TriShift
public import OAI.NumberTheory.Langlands.AcToCategory
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
Ordinary triangle-level axioms about the homotopy category, and relations.
Here the homotopy category is presented by generation and Hom-groups
on the cells; we don't need its universal mapping property yet.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Derived
open CategoryTheory Limits
open scoped Ac

variable {A : Ac.{0}} {C : TriCat.{0}}
variable (i : A ⥤ C) {X Y Z : A}

def arr (f : Mor X Y) : i.obj X ⟶ i.obj Y := i.map f.cat

lemma arr_seq (f : Mor X Y) (g : Mor Y Z) :
    arr i (f ≫ₐ g) = arr i f ≫ arr i g := i.map_comp f.cat g.cat

lemma arr_zero [i.Additive] : arr i (0 : Mor X Y) = 0 := i.map_zero _ _

lemma arr_id : arr i (aid X) = 𝟙 _ := i.map_id _

lemma arr_comp {D : TriCat.{0}} (F : C ⥤ D) (f : Mor X Y) :
    arr (i ⋙ F) f = F.map (arr i f) := rfl

def Generates : Prop :=
  ∀ P, C.Stable P → (∀ X, P (i.obj X)) → ∀ Y, P Y

structure StrictFF : Prop where
  inject {X Y : A} {f g : Mor X Y} : arr i f = arr i g → f = g
  full {X Y : A} (f : i.obj X ⟶ i.obj Y) : ∃ g : Mor X Y, arr i g = f

def Orth (Y : C) : Prop :=
  ∀ X (f : i.obj X ⟶ Y), f = 0

structure Complexes : Prop extends StrictFF i where
  orth (X : A) {n : ℤ} : n ≠ 0 → Orth i (C.shift (i.obj X) n)
  generates : Generates i
  retract {X Y : C} (n : ℤ) :
    Retract X Y → Nonempty (Retract (C.shift X n) (C.shift Y n))

def Tot (T : C) : Prop :=
  ∃ (X Y Z : A) (f : Mor X Y) (g : Mor Y Z) (B : C)
    (u : i.obj Y ⟶ B) (v : B ⟶ i.obj Z) (w : i.obj Z ⟶ T),
    ShortA f g ∧ C.tri (arr i f) u ∧ u ≫ v = arr i g ∧ C.tri v w

def Eff [Abel A] (Y : C) : Prop :=
  ∀ X (f : i.obj X ⟶ Y), ∃ (T : A) (p : Mor T X), p.Epic ∧ arr i p ≫ f = 0

def ExactShort : Prop :=
  ∀ ⦃X Y Z : A⦄ ⦃u : Mor X Y⦄ ⦃v : Mor Y Z⦄,
    ShortA u v → C.tri (arr i u) (arr i v)

structure Heart [Abel A] : Prop extends StrictFF i where
  short : ExactShort i
  neg (X : A) {n : ℤ} : n < 0 → Orth i (C.shift (i.obj X) n)
  pos (X : A) {n : ℤ} : 0 < n → Eff i (C.shift (i.obj X) n)
  generates : Generates i

end OAI.NumberTheory.Langlands.Derived
