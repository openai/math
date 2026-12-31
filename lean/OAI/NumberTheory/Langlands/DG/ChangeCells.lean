module

public import OAI.NumberTheory.Langlands.DG.Generator
public import OAI.NumberTheory.Langlands.DG.FullDom
public import Mathlib.CategoryTheory.Linear.FunctorCategory

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace cpx

open _root_.CategoryTheory

/-!
Changing cells by local isomorphisms. We package target cells on fixed index.
-/

variable {C : Type} [Category.{0} C]

namespace ChangeCells

def span : false ⟶ true := homOfLE (by decide)

theorem absurd (f : true ⟶ false) : False := (by decide : ¬true ≤ false) (leOfHom f)

def pairObj (X Y : C) : Bool → C
  | false => X
  | true => Y

def pairMap {X Y : C} (f : X ⟶ Y) : ∀ {b b' : Bool}, (b ⟶ b') →
    (pairObj X Y b ⟶ pairObj X Y b')
  | false, false, _ => 𝟙 _
  | true, true, _ => 𝟙 _
  | false, true, _ => f
  | true, false, z => (absurd z).elim

def pair {X Y : C} (f : X ⟶ Y) : Bool ⥤ C where
  obj := pairObj X Y
  map := pairMap f
  map_id b := by cases b <;> rfl
  map_comp {b c d} x y := by
    cases b <;> cases c <;> cases d <;> first
      | exact (Category.id_comp _).symm
      | exact (Category.comp_id _).symm
      | exact (absurd x).elim
      | exact (absurd y).elim

def sq {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (a : X ⟶ X') (b : Y ⟶ Y') (e : f ≫ b = a ≫ g) :
    pair f ⟶ pair g where
  app
  | false => a
  | true => b

  naturality i j t := by
    cases i <;> cases j
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact e
    · exact (absurd t).elim
    · exact (Category.id_comp _).trans (Category.comp_id _).symm

variable (u : ∀ {X Y : C}, (X ⟶ Y) → Prop)

abbrev Source := FullDom (fun f : Bool ⥤ C => u (f.map span))

def side (b : Bool) : Source u ⥤ C :=
  FullDom.inc _ ⋙ (evaluation _ _).obj b

instance [Preadditive C] (b) : (side u b).Additive :=
  ⟨fun {_ _ _ _} => rfl⟩

def flip : side u false ⟶ side u true where
  app z := z.val.map span
  naturality x y a := (NatTrans.naturality (show x.val ⟶ y.val from a) span).symm

theorem split {X Y : Source u} {f g : X ⟶ Y}
    (h₀ : (side u false).map f = (side u false).map g)
    (h₁ : (side u true).map f = (side u true).map g) : f = g :=
  NatTrans.ext (funext fun | false => h₀ | true => h₁)

end ChangeCells


variable [Preadditive C] [Linear ℚ C]
variable (X : (cpx C).Obj) (y : X.idx → C) (d : ∀ i j, y i ⟶ y j)
    (grade : ∀ i j, X.shift i ≠ X.shift j + 1 → d i j = 0)
    (sq_zero : ∀ i j, ∑ k, d i k ≫ d k j = 0)
    (η : ∀ i, X.cell i ⟶ y i)
    (comm : ∀ i j, η i ≫ d i j = X.d i j ≫ η j)

namespace ChangeCells

variable (u : ∀ {X Y : C}, (X ⟶ Y) → Prop) (h : ∀ i, u (η i))

include h in
def corners (i : X.idx) : Source u := ⟨pair (η i), h i⟩

include comm in
def differential (i j) : corners X y η u h i ⟶ corners X y η u h j :=
  sq _ _ (comm i j)

include grade sq_zero comm in
def lift : (cpx (Source u)).Obj :=
  mk X.idx (corners X y η u h) X.shift (differential X y d η comm u h)
    (by
      intro i j e
      apply split
      · exact X.d_zero i j e
      · exact grade i j e)
    (by
      intro i j
      apply split <;> rw [Functor.map_sum]
      · exact X.d_sq i j
      · exact sq_zero i j)

end ChangeCells


theorem isIso_along [MoritaLaw] {D : DGCat} [Stable D] (p : Enh (cpx C) D)
    (h : ∀ i, IsIso (p.h.map ((ι C).map (η i)))) :
    IsIso (p.h.map ((cpx C).π (along X (mk X.idx y X.shift d grade sq_zero)
      (Equiv.refl X.idx) (fun _ => rfl) η comm))) := by
  let u {a b : C} (f : a ⟶ b) := IsIso (p.h.map ((ι C).map f))
  exact isIso_mapped p (ChangeCells.flip u) (fun x => x.ok)
    (ChangeCells.lift X y d grade sq_zero η comm u h)

end cpx
end OAI.NumberTheory.Langlands.DG
