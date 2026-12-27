module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Cyl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.EnvScheme
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Binary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mul
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Cylinders from tensor
-/

@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory BraidedCategory
open SharedCat

variable {R A : Type u}
  [SmallCategory R] [MonoidalCategory R] [SymmetricCategory R]
  [SmallCategory A] [Abelian A]
  {F : R ⥤ A}
  {X Y Z X' Y' Z' : R}

namespace Cyl

open Functor.LaxMonoidal

variable [MonoidalCategory A] [TensorExact A]

/-- Realization with a right action on the `T`-objects. -/
structure Action (T F : R ⥤ A) [F.Monoidal] where
  iso (X Y : R) : T.obj X ⊗ F.obj Y ≅ T.obj (X ⊗ Y)
  naturality {X Y X' Y' : R} (f : X ⟶ X') (g : Y ⟶ Y') :
    (T.map f ⊗ₘ F.map g) ≫ (iso X' Y').hom = (iso X Y).hom ≫ T.map (f ⊗ₘ g)
  assoc (X Y Z : R) :
    (iso X Y).hom ▷ _ ≫ (iso (X ⊗ Y) Z).hom ≫ T.map (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫ _ ◁ μ F Y Z ≫ (iso X (Y ⊗ Z)).hom
  unit (X : R) :
    _ ◁ ε F ≫ (iso X (𝟙_ R)).hom ≫ T.map (ρ_ X).hom = (ρ_ (T.obj X)).hom

variable {T : R ⥤ A}

omit [MonoidalCategory A] [TensorExact A] in
private lemma push_top {X Y : A} (f : X ⟶ Y) [Epi f] : Subobject.push f ⊤ = ⊤ := by
  rw [Subobject.push_top, Subobject.image_eq_top_iff]
  infer_instance

def Action.cyl [F.Monoidal] (d : Action T F) : Cyl T where
  left Y a := (a.tensor ⊤).push (d.iso _ Y).hom
  left_bot _ _ := by rw [Subobject.bot_tensor, Subobject.push_bot]
  left_top _ _ := by rw [Subobject.tensor_top_top, push_top]
  left_inf _ _ _ := by rw [Subobject.inf_tensor, Subobject.push_inf]
  left_sup _ _ _ := by rw [Subobject.sup_tensor, Subobject.push_sup]
  left_maps g _ _ h := by
    rw [Subobject.MapsTo, ← Subobject.push_comp, ← d.naturality, Subobject.push_comp,
      Subobject.push_tensor]
    exact Subobject.push_mono _ (Subobject.tensor_mono h le_top)
  left_unit {X} a := by
    simpa only [Subobject.push_comp, Subobject.push_tensor_whiskerLeft, push_top] using
      ((congrArg (Subobject.push · (a.tensor ⊤)) (d.unit X)).trans
        (Subobject.push_tensor_top_rightUnitor _))
  left_assoc {X} Y Z a := by
    simpa only [Subobject.push_comp, Subobject.push_tensor_whiskerRight,
      Subobject.push_tensor_associator, Subobject.tensor_top_top,
      Subobject.push_tensor_whiskerLeft, push_top] using
      congrArg (Subobject.push · ((a.tensor ⊤).tensor ⊤)) (d.assoc X Y Z)

section Self
variable (F)

def Action.self [F.Monoidal] : Action F F where
  iso := Functor.Monoidal.μIso F
  naturality := μ_natural F
  assoc := associativity F
  unit X := (right_unitality F X).symm

variable [SymmetricCategory A] [F.Braided]

def ofBraided : Cyl F := (Action.self F).cyl

lemma ofBraided_left_eq (Y : R) (a : Subobject (F.obj X)) :
    (ofBraided F).left Y a = (a.tensor ⊤).push (μ F X Y) := rfl

lemma ofBraided_right_eq (X : R) (b : Subobject (F.obj Y)) :
    (ofBraided F).right X b =
      ((⊤ : Subobject (F.obj X)).tensor b).push (μ F X Y) := by
  rw [right, ofBraided_left_eq, ← Subobject.push_comp, Functor.LaxBraided.braided,
    Subobject.push_comp, Subobject.push_tensor_braiding]

lemma ofBraided_left (Y : R) (a : Subobject (F.obj X)) :
    (ofBraided F).left Y a = leftCut F Y a := by
  rw [ofBraided_left_eq, leftCut, Subobject.image_comp, Subobject.tensor_top]
  rfl

lemma ofBraided_right (X : R) (b : Subobject (F.obj Y)) :
    (ofBraided F).right X b = rightCut F X b := by
  rw [ofBraided_right_eq, rightCut, Subobject.image_comp, Subobject.top_tensor]
  rfl

lemma ofBraided_rect (a : Subobject (F.obj X)) (b : Subobject (F.obj Y)) :
    (ofBraided F).rect a b = (a.tensor b).push (μ F X Y) := by
  rw [rect, ofBraided_left_eq, ofBraided_right_eq, ← Subobject.push_inf,
    ← Subobject.tensor_eq_inf]

variable [Length A] [Length.Multiplicative A]

lemma size_ofBraided_rect (a : Subobject (F.obj X)) (b : Subobject (F.obj Y)) :
    size ((ofBraided F).rect a b) = size a * size b := by
  rw [ofBraided_rect, size_push_of_mono, size_tensor]

lemma size_leftCut (Y : R) (a : Subobject (F.obj X)) :
    size (leftCut F Y a) = size a * len (F.obj Y) := by
  rw [← ofBraided_left, ← rect_top, size_ofBraided_rect, size_top]

lemma size_rightCut (X : R) (b : Subobject (F.obj Y)) :
    size (rightCut F X b) = len (F.obj X) * size b := by
  rw [← ofBraided_right, ← top_rect, size_ofBraided_rect, size_top]

end Self
end Cyl

variable [MonoidalCategory A]

/-- Prefix an auxiliary factor to every realized label. Object formula
`S ⊗ F.obj X` definitionally at implicit transparency. -/
@[instance_reducible]
def pref (F : R ⥤ A) (S : A) : R ⥤ A where
  obj X := S ⊗ F.obj X
  map f := S ◁ F.map f
  map_id X := by rw [F.map_id, whiskerLeft_id]
  map_comp f g := by rw [F.map_comp, whiskerLeft_comp]

instance [Preadditive R] [F.Additive] [MonoidalPreadditive A] (S : A) :
    (pref F S).Additive :=
  inferInstanceAs (F ⋙ tensorLeft S).Additive

omit [Abelian A] [MonoidalCategory R] [SymmetricCategory R] in
lemma pref_obj (F : R ⥤ A) (S : A) (X : R) :
    (pref F S).obj X = S ⊗ F.obj X := rfl

omit [Abelian A] [MonoidalCategory R] [SymmetricCategory R] in
lemma pref_map (F : R ⥤ A) (S : A) (f : X ⟶ Y) :
    (pref F S).map f = S ◁ F.map f := rfl

namespace Cyl

open Functor.LaxMonoidal

variable (F) (S : A)

section
variable [F.Monoidal]

def prefIso (X Y : R) : (S ⊗ F.obj X) ⊗ F.obj Y ≅ S ⊗ F.obj (X ⊗ Y) :=
  α_ _ _ _ ≪≫ whiskerLeftIso S (Functor.Monoidal.μIso F X Y)

omit [Abelian A] [SymmetricCategory R] in
lemma prefIso_hom (X Y : R) :
    (prefIso F S X Y).hom = (α_ _ _ _).hom ≫ S ◁ μ F X Y := rfl

def prefAction : Action (pref F S) F where
  iso := prefIso F S
  naturality f g := by
    simp only [pref_map, pref_obj, prefIso_hom]
    rw [← id_tensorHom S (F.map f), associator_naturality_assoc, id_tensorHom,
      ← whiskerLeft_comp, μ_natural, whiskerLeft_comp, Category.assoc]
  assoc X Y Z := by
    simp only [pref_map, pref_obj, prefIso_hom, comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle_assoc,
      ← whiskerLeft_comp, ← whiskerLeft_comp, associativity]
    simp only [whiskerLeft_comp]
    rw [pentagon_assoc, associator_naturality_right_assoc]
  unit X := by
    simp only [pref_map, pref_obj, prefIso_hom, Category.assoc]
    rw [associator_naturality_right_assoc,
      ← whiskerLeft_comp, ← whiskerLeft_comp, ← right_unitality, ← rightUnitor_tensor_hom]

end

variable [TensorExact A] [SymmetricCategory A] [F.Braided]

def byObject : Cyl (pref F S) := (prefAction F S).cyl

lemma byObject_left (Y : R) (a : Subobject (S ⊗ F.obj X)) :
    (byObject F S).left Y a = (a.tensor ⊤).push (prefIso F S X Y).hom := rfl

lemma prefIso_push (s : Subobject S) (a : Subobject (F.obj X)) (b : Subobject (F.obj Y)) :
    ((s.tensor a).tensor b).push (prefIso F S X Y).hom =
      s.tensor ((ofBraided F).rect a b) := by
  rw [prefIso_hom, Subobject.push_comp, Subobject.push_tensor_associator,
    Subobject.push_tensor_whiskerLeft, ofBraided_rect]

lemma byObject_left_tensor (Y : R) (s : Subobject S) (a : Subobject (F.obj X)) :
    (byObject F S).left Y (s.tensor a) = s.tensor (leftCut F Y a) := by
  rw [byObject_left, prefIso_push, rect_top, ofBraided_left]

lemma byObject_right_tensor (X : R) (s : Subobject S) (b : Subobject (F.obj Y)) :
    (byObject F S).right X (s.tensor b) = s.tensor (rightCut F X b) := by
  rw [right, byObject_left_tensor, pref_map, Subobject.push_tensor_whiskerLeft,
    ← ofBraided_left, left_braid, ofBraided_right]

lemma byObject_rect_right (a : Subobject (S ⊗ F.obj X)) (b : Subobject (F.obj Y)) :
    (byObject F S).rect a ((⊤ : Subobject S).tensor b) =
      (a.tensor b).push (prefIso F S X Y).hom := by
  rw [rect, byObject_left, byObject_right_tensor, ← ofBraided_right, ← top_rect,
    ← prefIso_push, ← Subobject.push_inf, Subobject.tensor_top_top, ← Subobject.tensor_eq_inf]

variable [Length A] [Length.Multiplicative A]

lemma size_byObject_rect_right (a : Subobject (S ⊗ F.obj X)) (b : Subobject (F.obj Y)) :
    size ((byObject F S).rect a ((⊤ : Subobject S).tensor b)) = size a * size b := by
  rw [byObject_rect_right, size_push_of_mono, size_tensor]

lemma size_byObject_rect_left (a : Subobject (F.obj X)) (b : Subobject (S ⊗ F.obj Y)) :
    size ((byObject F S).rect ((⊤ : Subobject S).tensor a) b) = size a * size b := by
  rw [← rect_braid, size_push_of_mono, size_byObject_rect_right, mul_comm]

lemma size_byObject_left (Y : R) (a : Subobject (S ⊗ F.obj X)) :
    size ((byObject F S).left Y a) = size a * len (F.obj Y) := by
  rw [byObject_left, size_push_of_mono, size_tensor, size_top]

lemma size_byObject_right (X : R) (b : Subobject (S ⊗ F.obj Y)) :
    size ((byObject F S).right X b) = len (F.obj X) * size b := by
  rw [right, size_push_of_mono, size_byObject_left, mul_comm]

end Cyl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles
