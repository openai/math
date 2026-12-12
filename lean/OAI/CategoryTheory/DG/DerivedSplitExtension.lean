import OAI.CategoryTheory.DG.DerivedTensor
import OAI.CategoryTheory.DG.SplitRestriction

/-!
Derived restriction and evaluation compare universal extensions of split diagrams with left Kan
extensions on active arrows.
-/

/-! ## Derived left Kan extensions of `SplitDiagram` -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false

universe v v' u u'

open MonoidalCategory

variable {J K L : Type} [SmallCategory J] [SmallCategory K] [SmallCategory L]
  [HasProjections J] [HasProjections K] [HasProjections L]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Relative C]

namespace SplitDiagram

variable {X Y : SplitDiagram J C}

theorem homotopical_forget : Homotopical (forget J C) := fun _ _ _ w x => w x.underlying

def derivedForget : HoAction (fun X : SplitDiagram J C => X.activeCat) :=
  homotopical_forget.hoAction

theorem derivedForget_ho (f : X ⟶ Y) :
    derivedForget (ho f) = ho ((forget J C).map f) :=
  homotopical_forget.map_ho _

def derivedEval (x : J) : HoAction (fun X : SplitDiagram J C => X.obj x) :=
  derivedForget.trans (hoEval ⟨x⟩)

theorem see_derivedForget (x : ActiveCat J) (f : DerivedHom X Y) :
    hoEval x (derivedForget f) = derivedEval x.underlying f := rfl

theorem derivedEval_ho (x : J) (f : X ⟶ Y) :
    derivedEval x (ho f) = ho (f.app x) := by
  rw [derivedEval, HoAction.trans_apply, derivedForget_ho, hoEval_ho]
  rfl

@[reassoc]
theorem derivedEval_natural {x y : J} {g : x ⟶ y} (h : Active g) (f : DerivedHom X Y) :
    derivedEval x f ≫ ho (Y.map h) = ho (X.map h) ≫ derivedEval y f :=
  hoEval_natural (i := (⟨x⟩ : ActiveCat J)) (j := (⟨y⟩ : ActiveCat J)) (ActiveCat.Hom.mk g h)
    (derivedForget f)

@[reassoc]
theorem derivedEval_unit {e : J} (h : IsEmpty (Slot e)) (f : DerivedHom X Y) :
    derivedEval e f ≫ ho (Y.unit h).hom = ho (X.unit h).hom := by
  let k : HoAction (fun _ : SplitDiagram J C => 𝟙_ C) :=
    ⟨fun _ => 𝟙 _, fun _ => rfl, fun _ _ => (id_comp _).symm⟩
  simpa [k] using
    HoAction.natural (derivedEval e) k (fun X => ho (X.unit h).hom) (by
      intro _ _ u
      change _ = _ ≫ 𝟙 _
      rw [derivedEval_ho, ← ho_comp, u.unit, comp_id]) f

variable [RelativeTensor C]

private def tensorEval (a b : J) : SplitDiagram J C ⥤ C where
  obj X := X.obj a ⊗ X.obj b
  map f := f.app a ⊗ₘ f.app b
  map_id X := by simp
  map_comp f g := by simp

def derivedTensorEval (a b : J) :
    HoAction (fun X : SplitDiagram J C => X.obj a ⊗ X.obj b) :=
  Homotopical.hoAction (F := tensorEval a b) (fun _ _ _ h => (h a).tensor (h b))

theorem derivedTensorEval_ho (a b : J) (f : X ⟶ Y) :
    derivedTensorEval a b (ho f) = ho (f.app a ⊗ₘ f.app b) :=
  by rw [derivedTensorEval, Homotopical.hoAction_apply, Homotopical.map_ho]; rfl

@[reassoc]
theorem derivedEval_split {x a b : J} {p : x ⟶ a} {q : x ⟶ b}
    (c : Cuts p q) (f : DerivedHom X Y) :
    derivedEval x f ≫ ho (Y.split c) = ho (X.split c) ≫ derivedTensorEval a b f :=
  HoAction.natural (derivedEval x) (derivedTensorEval a b) (fun X => ho (X.split c)) (by
    intro _ _ u
    rw [derivedEval_ho, derivedTensorEval_ho, ← ho_comp, ← ho_comp, u.split]) f

theorem split_isIso_iff {x a b : J} {p : x ⟶ a} {q : x ⟶ b}
    (c : Cuts p q) (f : DerivedHom X Y) [IsIso f] :
    IsIso (ho (X.split c)) ↔ IsIso (ho (Y.split c)) := by
  constructor
  · intro h
    have : IsIso (derivedEval x f ≫ ho (Y.split c)) := by
      rw [derivedEval_split]; infer_instance
    exact IsIso.of_isIso_comp_left (derivedEval x f) _
  · intro h
    have : IsIso (ho (X.split c) ≫ derivedTensorEval a b f) := by
      rw [← derivedEval_split]; infer_instance
    exact IsIso.of_isIso_comp_right _ (derivedTensorEval a b f)

theorem segal_congr [HasCofFactorization C] [CofCategory C]
    (f : DerivedHom X Y) [IsIso f] : X.Segal ↔ Y.Segal :=
  ⟨fun h _ _ _ _ _ c => CofCategory.sat _ ((split_isIso_iff c f).mp (h c).isIso),
   fun h _ _ _ _ _ c => CofCategory.sat _ ((split_isIso_iff c f).mpr (h c).isIso)⟩

end SplitDiagram

open SplitDiagram
variable {u : J ⥤ K} {v : K ⥤ L}

namespace PreservesCuts

variable (s : PreservesCuts u) (t : PreservesCuts v)

def derivedPull : HoAction (s.pullObj (C := C)) :=
  (s.homotopical_pull C).hoAction

theorem derivedPull_ho {X Y : SplitDiagram K C} (f : X ⟶ Y) :
    s.derivedPull (ho f) = ho ((s.pull C).map f) :=
  (s.homotopical_pull C).map_ho _

theorem comp_derivedPull {X Y : SplitDiagram L C} (f : DerivedHom X Y) :
    (s.comp t).derivedPull f = s.derivedPull (t.derivedPull f) :=
  HoAction.same (s.comp t).derivedPull (t.derivedPull.trans s.derivedPull) (by
    intros; rw [HoAction.trans_apply, derivedPull_ho, derivedPull_ho, derivedPull_ho]; rfl) f

theorem derivedForget_derivedPull {X Y : SplitDiagram K C} (f : DerivedHom X Y) :
    derivedForget (s.derivedPull f) = res s.activeCat (derivedForget f) :=
  HoAction.same (s.derivedPull.trans derivedForget) (derivedForget.trans (res s.activeCat)) (by
    intros
    rw [HoAction.trans_apply, HoAction.trans_apply, derivedPull_ho, derivedForget_ho,
        derivedForget_ho, res_ho]
    rfl) f

theorem derivedEval_derivedPull {X Y : SplitDiagram K C} (x : J) (f : DerivedHom X Y) :
    derivedEval x (s.derivedPull f) = derivedEval (u.obj x) f :=
  calc
    _ = hoEval ⟨x⟩ (derivedForget (s.derivedPull f)) := rfl
    _ = _ := by rw [derivedForget_derivedPull, hoEval_res]; rfl

variable {X : SplitDiagram J C} {Y : SplitDiagram K C} {Z : SplitDiagram L C}

abbrev DerivedUniversal (f : DerivedHom X (s.pullObj Y)) : Prop :=
  UniversalArrow s.derivedPull f

abbrev underlyingMap (f : DerivedHom X (s.pullObj Y)) :
    DerivedHom X.activeCat (s.activeCat ⋙ Y.activeCat) :=
  derivedForget f

variable (C) in

def DetectsDerivedExtension : Prop :=
  ∀ ⦃X : SplitDiagram J C⦄ ⦃Y : SplitDiagram K C⦄ (f : DerivedHom X (s.pullObj Y)),
    s.DerivedUniversal f ↔ IsLan s.activeCat (s.underlyingMap f)

variable (C) in

def InitialLan : Prop :=
  ∀ ⦃X : SplitDiagram J C⦄ ⦃Y : SplitDiagram K C⦄ (_ : IsInitial X) (_ : IsInitial Y)
    (f : X ⟶ s.pullObj Y), IsLan s.activeCat (s.underlyingMap (ho f))

theorem underlyingMap_post {Y' : SplitDiagram K C} (f : DerivedHom X (s.pullObj Y))
    (g : DerivedHom Y Y') :
    s.underlyingMap (f ≫ s.derivedPull g) = s.underlyingMap f ≫ res s.activeCat
      (derivedForget g) := by
  rw [underlyingMap, HoAction.comp, derivedForget_derivedPull]

theorem underlyingMap_ho (f : X ⟶ s.pullObj Y) :
    s.underlyingMap (ho f) = ho ((forget J C).map f) :=
  derivedForget_ho f

variable {s t}

/-- Prove the criterion on one chosen extension per X. -/
theorem DetectsDerivedExtension.of_exists
    (test : ∀ ⦃Y Y' : SplitDiagram K C⦄ (g : DerivedHom Y Y'), IsIso (derivedForget g) → IsIso g)
    (wit : ∀ X : SplitDiagram J C, ∃ (Y : SplitDiagram K C) (f : DerivedHom X (s.pullObj Y)),
      s.DerivedUniversal f ∧ IsLan s.activeCat (s.underlyingMap f)) : s.DetectsDerivedExtension C := by
  intro X Y f
  obtain ⟨Y', u, hu, bu⟩ := wit X
  rw [← hu.fac f, underlyingMap_post]
  exact (hu.post_iff _).trans (((show IsIso (hu.desc f) ↔ IsIso (derivedForget (hu.desc f))
    from ⟨fun _ => inferInstance, test _⟩).trans (bu.post_iff _).symm))

end PreservesCuts

end

end OAI.CategoryTheory.DG
