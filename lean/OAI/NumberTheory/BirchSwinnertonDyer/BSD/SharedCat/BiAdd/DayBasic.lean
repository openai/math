module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd

/-!
## Nested action on universal realizations

For a biadditive `μ : P × Q → R` we use a continuation-like
extension to observations. This is simply
```
   (μ.day F G)(T) := F (p ↦ G (q ↦ T (μ p q))).
```
It behaves like a Day convolution, in particular it agrees with
the original operation on represented observations. There is an
order here; we do **not** assume symmetry for arbitrary observations.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Category Functor Limits Preadditive
open BSD.P2

namespace BSD.SharedCat.BiAdd

variable {A B C D : Type*}
  [Category* A] [Category* B] [Category* C] [Category* D]
  [Preadditive A] [Preadditive B] [Preadditive C] [Preadditive D]

/-- Restrict a test along the right input at each left object. -/
def focus (μ : BiAdd A B C) (T : C ⥤+ D) : A ⥤ (B ⥤+ D) :=
  (additiveFunctor B D).lift
    (μ.toFunctor ⋙ (whiskeringRight B C D).obj T.obj)
    (fun x ↦ show (μ.left x ⋙ T.obj).Additive from inferInstance)

instance (μ : BiAdd A B C) (T : C ⥤+ D) : (μ.focus T).Additive := by
  unfold focus
  infer_instance

def focusFunctor (μ : BiAdd A B C) : (C ⥤+ D) ⥤ A ⥤ (B ⥤+ D) where
  obj := μ.focus
  map f := {
    app := fun x ↦ ⟨whiskerLeft (μ.left x) f.hom⟩
    naturality := fun _ _ g ↦ by
      ext y; exact f.hom.naturality (μ.map g (𝟙 y)) }
  map_id _ := rfl
  map_comp _ _ := rfl

instance (μ : BiAdd A B C) : (μ.focusFunctor (D := D)).Additive where
  map_add := rfl


def observer (μ : BiAdd A B C) (G : (B ⥤+ D) ⥤+ D) :
    (C ⥤+ D) ⥤ (A ⥤+ D) :=
  (additiveFunctor A D).lift
    (μ.focusFunctor ⋙ (whiskeringRight A (B ⥤+ D) D).obj G.obj)
    (fun T ↦ show (μ.focus T ⋙ G.obj).Additive from inferInstance)

instance (μ : BiAdd A B C) (G : (B ⥤+ D) ⥤+ D) : (μ.observer G).Additive := by
  unfold observer
  infer_instance

def observerFunctor (μ : BiAdd A B C) :
    ((B ⥤+ D) ⥤+ D) ⥤ (C ⥤+ D) ⥤ (A ⥤+ D) where
  obj := μ.observer
  map g := {
    app := fun T ↦ ⟨whiskerLeft (μ.focus T) g.hom⟩
    naturality := fun _ _ h ↦ by
      ext x; exact g.hom.naturality ((μ.focusFunctor.map h).app x) }
  map_id _ := rfl
  map_comp _ _ := rfl

instance (μ : BiAdd A B C) : (μ.observerFunctor (D := D)).Additive where
  map_add := rfl


@[local simp]
private theorem add_hom (P : ObjectProperty D) {x y : P.FullSubcategory} (f g : x ⟶ y) :
    (f + g).hom = f.hom + g.hom := rfl

set_option backward.isDefEq.respectTransparency false in
def precompose (H : C ⥤ A ⥤ B) [H.Additive] [∀ x, (H.obj x).Additive] :
    BiAdd (B ⥤+ D) C (A ⥤+ D) where
  obj F x := .of (H.obj x ⋙ F.obj)
  map f g := ⟨H.map g ◫ f.hom⟩
  map_id _ _ := by ext; simp
  map_comp _ _ _ _ := by ext; simp
  map_add₁ _ _ _ := by ext; simp
  map_add₂ _ _ _ := by ext; simp

universe h
variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]
  (μ : BiAdd P Q R)

def day : BiAdd (Obj P) (Obj Q) (Obj R) :=
  letI : ∀ G : Obj Q, (μ.observerFunctor.obj G).Additive := fun G ↦
    inferInstanceAs (μ.observer G).Additive
  precompose μ.observerFunctor

theorem day_obj (F : Obj P) (G : Obj Q) :
    (μ.day.obj F G).obj = μ.observer G ⋙ F.obj := rfl

variable {F F' : Obj P} {G G' : Obj Q}

theorem day_map (f : F ⟶ F') (g : G ⟶ G') (T : TestAb R) :
    (μ.day.map f g).hom.app T =
      f.hom.app ((μ.observer G).obj T) ≫ F'.obj.map ((μ.observerFunctor.map g).app T) :=
  NatTrans.hcomp_app (μ.observerFunctor.map g) f.hom T

/-- Day extends the original product on evaluations. -/
def dayReps : Compare μ μ.day (reps P) (reps Q) (reps R) where
  app p q := Iso.refl _
  naturality {p p' q q'} f g := by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    ext T : 3
    rw [day_map]
    change T.obj.map (μ.map f (𝟙 q)) ≫ T.obj.map (μ.map (𝟙 p') g) =
      T.obj.map (μ.map f g)
    rw [← T.obj.map_comp, μ.comp_map, Category.comp_id, Category.id_comp]


theorem day_map_id_right (f : F ⟶ F') (G : Obj Q) (T : TestAb R) :
    (μ.day.map f (𝟙 G)).hom.app T = f.hom.app ((μ.observer G).obj T) := by
  rw [day_map]
  refine (congrArg (fun e ↦ _ ≫ e) (F'.obj.map_id _)).trans ?_
  exact Category.comp_id _

theorem day_map_id_left (F : Obj P) (g : G ⟶ G') (T : TestAb R) :
    (μ.day.map (𝟙 F) g).hom.app T = F.obj.map ((μ.observerFunctor.map g).app T) := by
  rw [day_map]
  exact Category.id_comp _

def dayRightEval (G : Obj Q) (T : TestAb R) :
    μ.day.right G ⋙ Obj.eval T ≅ Obj.eval ((μ.observer G).obj T) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
    (Category.comp_id _).trans ((day_map_id_right μ f G T).trans (Category.id_comp _).symm)

def dayLeftEval (F : Obj P) (T : TestAb R) :
    μ.day.left F ⋙ Obj.eval T ≅ μ.observerFunctor.flip.obj T ⋙ F.obj :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun g ↦
    (Category.comp_id _).trans ((day_map_id_left μ F g T).trans (Category.id_comp _).symm)


variable (J : Type*) [Category* J]

section

variable [HasLimitsOfShape J AddCommGrpCat.{h}]

omit [HasLimitsOfShape J AddCommGrpCat.{h}] in
private theorem preservesLimits_pointwise {S : Type*} [Category* S] [Preadditive S]
    {X : Type*} [Category* X] (H : X ⥤ S ⥤+ AddCommGrpCat.{h})
    (hH : ∀ s, PreservesLimitsOfShape J
      ((H ⋙ AdditiveFunctor.forget _ _) ⋙ (evaluation _ _).obj s)) :
    PreservesLimitsOfShape J H :=
  letI := preservesLimitsOfShape_of_evaluation (H ⋙ AdditiveFunctor.forget _ _) J hH
  preservesLimitsOfShape_of_reflects_of_preserves H (AdditiveFunctor.forget _ _)

instance (T : TestAb R) : PreservesLimitsOfShape J (μ.observerFunctor.flip.obj T) :=
  preservesLimits_pointwise J _ (fun p ↦ show
    PreservesLimitsOfShape J (Obj.eval ((μ.focus T).obj p)) from inferInstance)

instance (G : Obj Q) : PreservesLimitsOfShape J (μ.day.right G) :=
  preservesLimits_pointwise J _ (fun T ↦
    preservesLimitsOfShape_of_natIso (μ.dayRightEval G T).symm)

instance (F : Obj P) [PreservesLimitsOfShape J F.obj] :
    PreservesLimitsOfShape J (μ.day.left F) :=
  preservesLimits_pointwise J _ (fun T ↦
    preservesLimitsOfShape_of_natIso (μ.dayLeftEval F T).symm)

end


instance (G : Obj Q) : PreservesFiniteLimits (μ.day.right G) := ⟨fun _ ↦ inferInstance⟩

instance (F : Obj P) [PreservesFiniteLimits F.obj] : PreservesFiniteLimits (μ.day.left F) :=
  ⟨fun _ ↦ inferInstance⟩

section

variable [HasColimitsOfShape J AddCommGrpCat.{h}]

omit [HasColimitsOfShape J AddCommGrpCat.{h}] in
private theorem preservesColimits_pointwise {S : Type*} [Category* S] [Preadditive S]
    {X : Type*} [Category* X] (H : X ⥤ S ⥤+ AddCommGrpCat.{h})
    (hH : ∀ s, PreservesColimitsOfShape J
      ((H ⋙ AdditiveFunctor.forget _ _) ⋙ (evaluation _ _).obj s)) :
    PreservesColimitsOfShape J H :=
  letI := preservesColimitsOfShape_of_evaluation (H ⋙ AdditiveFunctor.forget _ _) J hH
  preservesColimitsOfShape_of_reflects_of_preserves H (AdditiveFunctor.forget _ _)

instance (T : TestAb R) : PreservesColimitsOfShape J (μ.observerFunctor.flip.obj T) :=
  preservesColimits_pointwise J _ (fun p ↦ show
    PreservesColimitsOfShape J (Obj.eval ((μ.focus T).obj p)) from inferInstance)

instance (G : Obj Q) : PreservesColimitsOfShape J (μ.day.right G) :=
  preservesColimits_pointwise J _ (fun T ↦
    preservesColimitsOfShape_of_natIso (μ.dayRightEval G T).symm)

instance (F : Obj P) [PreservesColimitsOfShape J F.obj] :
    PreservesColimitsOfShape J (μ.day.left F) :=
  preservesColimits_pointwise J _ (fun T ↦
    preservesColimitsOfShape_of_natIso (μ.dayLeftEval F T).symm)

end

instance (G : Obj Q) : PreservesFiniteColimits (μ.day.right G) := ⟨fun _ ↦ inferInstance⟩

instance (F : Obj P) [PreservesFiniteColimits F.obj] : PreservesFiniteColimits (μ.day.left F) :=
  ⟨fun _ ↦ inferInstance⟩
end BSD.SharedCat.BiAdd

end OAI.NumberTheory.BirchSwinnertonDyer
