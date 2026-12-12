import OAI.CategoryTheory.DG.SplitDiagram
import OAI.CategoryTheory.DG.UnderUnit

/-!
Compatible maps from the monoidal unit lift a split diagram to pointed objects. An initial nullary
object supplies such maps canonically.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory

variable {J : Type*} [Category* J] [HasProjections J]
  {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

@[ext] structure Pointing (X : SplitDiagram J C) where
  point (x : J) : 𝟙_ C ⟶ X.obj x
  natural {x y : J} {f : x ⟶ y} (h : Active f) :
    point x ≫ X.map h = point y
  unit {x : J} (e : IsEmpty (Slot x)) :
    point x ≫ (X.unit e).hom = 𝟙 _
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    point x ≫ X.split c = UnderUnit.pair (point a) (point b)

variable {X Y : SplitDiagram J C}

namespace Pointing

attribute [reassoc] natural unit split

open Under

def pointed (r : Pointing X) : SplitDiagram J (Under (𝟙_ C)) where
  obj x := Under.mk (r.point x)
  map h := homMk (X.map h) (r.natural h)
  split c := homMk (X.split c) (r.split c)
  unit e := isoMk (X.unit e) (r.unit e)
  map_id x := UnderMorphism.ext <| X.map_id x
  map_comp h k := UnderMorphism.ext <| X.map_comp h k
  unit_natural f hx hy := UnderMorphism.ext <| X.unit_natural f hx hy
  natural cx cy hf hl hr el er :=
    UnderMorphism.ext <| X.natural cx cy hf hl hr el er
  flip c := UnderMorphism.ext <| X.flip c
  cons c eq he := UnderMorphism.ext <| X.cons c eq he
  coassoc d e f g a b c := UnderMorphism.ext <| X.coassoc d e f g a b c

def along (r : Pointing X) (f : X ⟶ Y) : Pointing Y where
  point x := r.point x ≫ f.app x
  natural h := by rw [assoc, ← f.natural, r.natural_assoc]
  unit e := by rw [assoc, f.unit, r.unit]
  split c := by rw [assoc, f.split, r.split_assoc, UnderUnit.pair_comp]

def hom (r : Pointing X) (s : Pointing Y) (f : X ⟶ Y)
    (h : ∀ x, r.point x ≫ f.app x = s.point x) :
    r.pointed ⟶ s.pointed where
  app x := homMk (f.app x) (h x)
  natural k := UnderMorphism.ext (f.natural k)
  unit e := UnderMorphism.ext (f.unit e)
  split c := UnderMorphism.ext (f.split c)

lemma point_eq_unit_inv (r : Pointing X) {b : J} (e : IsEmpty (Slot b)) :
    r.point b = (X.unit e).inv :=
  (cancel_mono (X.unit e).hom).mp (by rw [r.unit, Iso.inv_hom_id])

lemma point_eq_of_nullary_arrow (r : Pointing X) {b x : J} (e : IsEmpty (Slot b)) {f : b ⟶ x}
    (h : Active f) : r.point x = (X.unit e).inv ≫ X.map h := by
  rw [← r.point_eq_unit_inv e, r.natural]

end Pointing

class HasInitialNullary (J : Type*) [Category* J] [HasProjections J] : Prop where
  exists_initial : ∃ b : J, IsEmpty (Slot b) ∧ ∀ x, ∃! _f : b ⟶ x, True

lemma HasInitialNullary.of_unique_hom {b : J} (hb : IsEmpty (Slot b))
    (i : ∀ x, b ⟶ x) (h : ∀ x (f : b ⟶ x), f = i x) :
    HasInitialNullary J :=
  ⟨_, hb, fun x => ⟨_, trivial, fun _ _ => h x _⟩⟩

private theorem active_of_nullary {b x : J} (hb : IsEmpty (Slot b)) (f : b ⟶ x) :
    Active f := fun s => (hb.false s).elim

private theorem cuts_nullary {b : J} (hb : IsEmpty (Slot b)) :
    Cuts (𝟙 b) (𝟙 b) :=
  ⟨Projects.id_mem _, Projects.id_mem _, Set.ext fun s => (hb.false s).elim⟩

private theorem split_nullary (X : SplitDiagram J C) {b : J} (hb : IsEmpty (Slot b)) :
    (X.unit hb).inv ≫ X.split (cuts_nullary hb) =
      UnderUnit.pair (X.unit hb).inv (X.unit hb).inv := by
  apply (cancel_mono ((X.unit hb).hom ▷ X.obj b)).mp
  rw [assoc, X.cons _ rfl, UnderUnit.pair, assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom, Iso.inv_hom_id, comp_id]
  monoidal

variable [HasInitialNullary J]

instance (X : SplitDiagram J C) : Subsingleton (Pointing X) where
  allEq r s := by
    obtain ⟨b, hb, hi⟩ := HasInitialNullary.exists_initial (J := J)
    exact Pointing.ext (funext fun x => (r.point_eq_of_nullary_arrow hb
          (active_of_nullary hb (hi x).exists.choose)).trans
      (s.point_eq_of_nullary_arrow hb _).symm)

theorem hasPointing (X : SplitDiagram J C) : Nonempty (Pointing X) := by
  obtain ⟨b, hb, h⟩ := HasInitialNullary.exists_initial (J := J)
  let i (x : J) := (h x).exists.choose
  have active (x) : Active (i x) := active_of_nullary hb _
  have same {x} (f g : b ⟶ x) : f = g := (h x).unique trivial trivial
  exact ⟨{
    point x := (X.unit hb).inv ≫ X.map (active x)
    unit e := by rw [assoc, X.unit_natural _ hb, Iso.inv_hom_id]
    natural := by
      intro x y f hf
      rw [assoc, ← X.map_comp]
      have aux {g : b ⟶ y} (hg : Active g) : X.map hg = X.map (active y) := by
        obtain rfl := same g (i y)
        rfl
      rw [aux]
    split := by
      intro x a b p q c
      rw [assoc, X.natural (cuts_nullary hb) c _ (active a) (active b) (same ..) (same ..),
        ← assoc, split_nullary, UnderUnit.pair_comp]
  }⟩

def SplitDiagram.pointing (X : SplitDiagram J C) : Pointing X := (hasPointing X).some

instance (X : SplitDiagram J C) : Unique (Pointing X) where
  default := X.pointing
  uniq _ := Subsingleton.elim _ _

theorem Pointing.compat (r : Pointing X) (s : Pointing Y) (f : X ⟶ Y) (x) :
    r.point x ≫ f.app x = s.point x :=
  congrArg (fun r : Pointing Y => r.point x) (Subsingleton.elim (r.along f) s)

def Pointing.map (r : Pointing X) (s : Pointing Y) (f : X ⟶ Y) :
    r.pointed ⟶ s.pointed :=
  r.hom s f (r.compat s f)

variable (J C) in
def SplitDiagram.pointed : SplitDiagram J C ⥤ SplitDiagram J (Under (𝟙_ C)) where
  obj X := X.pointing.pointed
  map {X Y} := X.pointing.map Y.pointing
  map_id _ := SplitDiagram.Hom.ext (funext fun _ => Under.UnderMorphism.ext rfl)
  map_comp _ _ := SplitDiagram.Hom.ext (funext fun _ => Under.UnderMorphism.ext rfl)

end

end OAI.CategoryTheory.DG
