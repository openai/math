import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import OAI.CategoryTheory.DG.HomotopyColimit

/-!
A relative tensor product descends to the homotopy category. Homotopical functors act on derived
cocones.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

set_option backward.isDefEq.respectTransparency false
open Limits MonoidalCategory

class LeftProper (C : Type u) [Category.{v} C] [HasCofFactorization C] [Relative C] : Prop where
  cobase : ∀ {X Y Z W : C} {i : X ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ W} {j : Z ⟶ W},
    IsPushout i f g j → cof C i → WeakEq f → WeakEq g

class CofibrantUnit (C : Type u) [Category.{v} C] [HasCofFactorization C] [HasInitial C]
    [MonoidalCategory C] : Prop where
  cofibrant : Cofibrant (𝟙_ C)

class RelativeTensor (C : Type u) [Category.{v} C] [Relative C]
    [MonoidalCategory C] : Prop where
  tensor : ∀ {x y z w : C} {f : x ⟶ y} {g : z ⟶ w},
    WeakEq f → WeakEq g → WeakEq (f ⊗ₘ g)

variable {C : Type u} [Category.{v} C] [Relative C]

section
variable [MonoidalCategory C] [RelativeTensor C]

theorem WeakEq.tensor {x y z w : C} {f : x ⟶ y} {g : z ⟶ w} :
    WeakEq f → WeakEq g → WeakEq (f ⊗ₘ g) :=
  RelativeTensor.tensor

theorem WeakEq.whiskerLeft {x y : C} {f : x ⟶ y} (wf : WeakEq f) (z : C) : WeakEq (z ◁ f) := by
  simpa using (WeakEq.id z).tensor wf

theorem WeakEq.whiskerRight {x y : C} {f : x ⟶ y} (wf : WeakEq f) (z : C) : WeakEq (f ▷ z) := by
  simpa using wf.tensor (WeakEq.id z)

theorem homotopical_left (z : C) : Homotopical (tensorLeft z) := fun _ _ _ wf => wf.whiskerLeft z

theorem homotopical_right (z : C) : Homotopical (tensorRight z) := fun _ _ _ wf => wf.whiskerRight z

end

namespace Homotopical
variable {D : Type u'} [Category.{v'} D] [Relative D]
  {J : Type} [SmallCategory J] {F : C ⥤ D} (d : Homotopical F)

def post (d : Homotopical F) : HoAction (fun X : J ⥤ C => X ⋙ F) :=
  Homotopical.hoAction (F := (whiskeringRight J C D).obj F) (fun _ _ _ wf j => d (wf j))

@[simp]
theorem post_ho {X Y : J ⥤ C} (f : X ⟶ Y) :
    d.post (ho f) = ho (whiskerRight f F) := by
  simp [post]

theorem hoEval_post {X Y : J ⥤ C} (f : DerivedHom X Y) (j : J) :
    hoEval j (d.post f) = d.map (hoEval j f) :=
  HoAction.same (d.post.trans (hoEval j)) ((hoEval j).trans d.hoAction) (by intros; simp) f

theorem res_post {X Y : J ⥤ C} (f : DerivedHom X Y) {I : Type} [SmallCategory I] (u : I ⥤ J) :
    res u (d.post f) = d.post (res u f) :=
  HoAction.same (d.post.trans (res u)) ((res u).trans d.post) (by
    intros; rw [HoAction.trans_apply, HoAction.trans_apply, post_ho, res_ho, res_ho, post_ho]; rfl) f

def mapCocone {X : J ⥤ C} {y : C} (d : Homotopical F) (f : DerivedHom X ((const J).obj y)) :
    DerivedHom (X ⋙ F) ((const J).obj (F.obj y)) :=
  d.post f ≫ ho (constComp J y F).hom

def KeepsColimits (d : Homotopical F) : Prop :=
  ∀ {J : Type} [SmallCategory J] {X : J ⥤ C} {y : C} {f : DerivedHom X ((const J).obj y)},
    IsHocolim f → IsHocolim (d.mapCocone f)

end Homotopical

class ContinuousTensor (C : Type u) [Category.{v} C] [Relative C]
    [MonoidalCategory C] [RelativeTensor C] : Prop where
  left (x : C) : (homotopical_left x).KeepsColimits

end

end OAI.CategoryTheory.DG

/-! ## Postcomposition with morphisms of derivators -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

variable {D : Type*} [Category* D] [Relative D]
variable {X : I ⥤ C} {Y : J ⥤ C}
variable {F G : C ⥤ D} (d : Homotopical F) (e : Homotopical G)

/-- $X$ sends the marked arrows $W$ to weak equivalences. -/
def Inverts (W : MorphismProperty I) (X : I ⥤ C) : Prop :=
  ∀ ⦃i j⦄ (f : i ⟶ j), W f → WeakEq (X.map f)

theorem Inverts.pre {W : MorphismProperty J} (h : Inverts W Y)
    {V : MorphismProperty I} (u : I ⥤ J) (s : V ≤ W.inverseImage u) :
    Inverts V (u ⋙ Y) :=
  fun _ _ f t => h _ (s f t)

theorem Inverts.post {W : MorphismProperty I} (h : Inverts W X) (d : Homotopical F) :
    Inverts W (X ⋙ F) := fun _ _ f t => d (h f t)

theorem Inverts.iso_iff [HasCofFactorization C] [CofCategory C]
    (W : MorphismProperty I) {Z : I ⥤ C} (f : DerivedHom X Z) [IsIso f] :
    Inverts W X ↔ Inverts W Z := by
  constructor
  · intro h i j g t
    have k := (h _ t).isIso
    apply CofCategory.sat
    rw [← isIso_comp_left_iff (hoEval i f), hoEval_natural]
    infer_instance
  · intro h i j g t
    have k := (h _ t).isIso
    apply CofCategory.sat
    rw [← isIso_comp_right_iff _ (hoEval j f), ← hoEval_natural]
    infer_instance

namespace Homotopical

def mapCone {x : C} (d : Homotopical F) (p : DerivedHom ((const I).obj x) X) :
    DerivedHom ((const I).obj (F.obj x)) (X ⋙ F) :=
  ho (constComp I x F).inv ≫ d.post p

theorem post_const_hom {x y : C} (a : DerivedHom x y) :
    d.post (hoConst I a) ≫ ho (constComp I y F).hom =
      ho (constComp I x F).hom ≫ hoConst I (d.map a) := by
  refine HoAction.natural ((hoConst I).trans d.post) (d.hoAction.trans (hoConst I))
    (fun x => ho (constComp I x F).hom) ?_ a
  intro _ _ b
  rw [HoAction.trans_apply, HoAction.trans_apply, hoConst_ho, post_ho, hoAction_apply, map_ho,
      hoConst_ho,
    ← ho_comp, ← ho_comp]
  congr 1
  ext
  exact (comp_id _).trans (id_comp _).symm

theorem whisker_natural (τ : F ⟶ G) {Z : I ⥤ C} (a : DerivedHom X Z) :
    d.post a ≫ ho (whiskerLeft Z τ) = ho (whiskerLeft X τ) ≫ e.post a :=
  HoAction.natural d.post e.post (fun Z => ho (whiskerLeft Z τ)) (by
    intro _ _ f
    rw [post_ho, post_ho, ← ho_comp, ← ho_comp]
    congr 1
    ext i
    exact τ.naturality (f.app i)) a

variable {E : Type*} [Category* E] [Relative E] {H : D ⥤ E} (h : Homotopical H)

theorem through (d : Homotopical F) (h : Homotopical H) :
    Homotopical (F ⋙ H) := fun _ _ _ w => h (d w)

theorem through_map {x y : C} (a : DerivedHom x y) :
    (d.through h).map a = h.map (d.map a) :=
  HoAction.same (d.through h).hoAction (d.hoAction.trans h.hoAction) (by
    intro _ _ f
    simp) a

theorem through_post {Z : I ⥤ C} (a : DerivedHom X Z) :
    (d.through h).post a = h.post (d.post a) :=
  HoAction.same (d.through h).post (d.post.trans h.post) (by
    intro _ _ f
    rw [HoAction.trans_apply, post_ho, post_ho, post_ho]
    rfl) a

theorem hoEval_mapCocone {x : C} (p : DerivedHom X ((const I).obj x)) (i : I) :
    hoEval i (d.mapCocone p) = d.map (hoEval i p) := by
  rw [mapCocone, HoAction.comp, hoEval_post, hoEval_ho]
  have h : (constComp I x F).hom.app i = 𝟙 (F.obj x) := rfl
  erw [h, ho_id, comp_id]

theorem mapCocone_natural {x y : C} (p : DerivedHom X ((const I).obj x)) (a : DerivedHom x y) :
    d.mapCocone (p ≫ hoConst I a) =
      d.mapCocone p ≫ hoConst I (d.map a) := by
  rw [mapCocone, HoAction.comp, mapCocone, assoc, post_const_hom, assoc]

theorem mapCocone_pull (u : I ⥤ J) (f : DerivedHom X (u ⋙ Y))
    {y : C} (p : DerivedHom Y ((const J).obj y)) :
    d.mapCocone (HocolimEquiv.pull u f p) =
      HocolimEquiv.pull u (Y := Y ⋙ F) (d.post f) (d.mapCocone p) := by
  erw [HocolimEquiv.pull, HocolimEquiv.pull, mapCocone, mapCocone, HoAction.comp, HoAction.comp,
      res_ho,
    res_post, assoc]
  rfl

theorem post_leftAt (u : I ⥤ J) (f : DerivedHom X (u ⋙ Y)) (j : J) :
    leftAt u (Y := Y ⋙ F) (d.post f) j = d.mapCocone (leftAt u f j) := by
  erw [leftAt, mapCocone, leftAt, HoAction.comp, post_ho, assoc, ← ho_comp, res_post]
  congr 2
  ext k
  exact (comp_id _).symm

theorem mapCocone_transform (τ : F ⟶ G) {x : C}
    (p : DerivedHom X ((const I).obj x)) :
    d.mapCocone p ≫ hoConst I (ho (τ.app x)) =
      ho (whiskerLeft X τ) ≫ e.mapCocone p := by
  let k := whisker_natural d e τ p
  rw [mapCocone, mapCocone, ← assoc, ← k, assoc, assoc,
    hoConst_ho, ← ho_comp, ← ho_comp]
  congr 2
  ext i
  exact ((id_comp _).trans (comp_id _).symm)

theorem through_mapCocone {x : C} (p : DerivedHom X ((const I).obj x)) :
    (d.through h).mapCocone p = h.mapCocone (d.mapCocone p) := by
  erw [mapCocone, mapCocone, mapCocone, through_post d h, HoAction.comp, post_ho, assoc, ← ho_comp]
  congr 2
  ext i
  change 𝟙 _ = H.map (𝟙 _) ≫ 𝟙 _
  rw [H.map_id, id_comp]

namespace KeepsColimits

variable {d e h}

theorem lan [ExtendsLeft C] [ExtendsLeft D] [PointwiseConservative D]
    (hd : d.KeepsColimits) {u : I ⥤ J} {f : DerivedHom X (u ⋙ Y)} (hf : IsLan u f) :
    IsLan u (Y := Y ⋙ F) (d.post f) := by
  rw [isLan_iff]
  intro j
  rw [post_leftAt]
  exact hd (hf.pointwise _)

theorem hocolimEquiv [ExtendsLeft C] (hd : d.KeepsColimits)
    {u : I ⥤ J} {f : DerivedHom X (u ⋙ Y)} (hf : HocolimEquiv u f) :
    HocolimEquiv u (Y := Y ⋙ F) (d.post f) := by
  obtain ⟨x, p, hp⟩ := ExtendsLeft.cone Y
  rw [HocolimEquiv.test _ _ (hd hp), ← mapCocone_pull]
  exact hd (hf.cocone hp)

theorem preservesHocolim [ExtendsLeft C] (hd : d.KeepsColimits)
    {u : I ⥤ J} (hf : PreservesHocolim u Y) :
    PreservesHocolim u (Y ⋙ F) := by
  simpa only [HoAction.id] using! hd.hocolimEquiv hf

theorem transform_iff (d : Homotopical F) (e : Homotopical G)
    (τ : F ⟶ G) (w : WeakEq τ) :
    d.KeepsColimits ↔ e.KeepsColimits := by
  suffices neat : ∀ {L : Type} [SmallCategory L] {Z : L ⥤ C} {x : C}
      (p : DerivedHom Z ((const L).obj x)),
      IsHocolim (d.mapCocone p) ↔ IsHocolim (e.mapCocone p) from
    ⟨fun hd _ _ _ _ _ hp => (neat _).mp (hd hp),
      fun he _ _ _ _ _ hp => (neat _).mpr (he hp)⟩
  intro L _ Z x p
  have ix := (w x).isIso
  have iz : IsIso (ho (whiskerLeft Z τ)) := WeakEq.isIso (fun i => w _)
  constructor
  · intro h
    have r := h.post (ho (τ.app x))
    rw [mapCocone_transform d e] at r
    simpa only [IsIso.inv_hom_id_assoc] using!
      r.pre (inv (ho (whiskerLeft Z τ)))
  · intro h
    have r := h.pre (ho (whiskerLeft Z τ))
    rw [← mapCocone_transform d e] at r
    have s := r.post (inv (ho (τ.app x)))
    rwa [assoc, ← HoAction.comp, IsIso.hom_inv_id, HoAction.id, comp_id] at s

theorem comp (hd : d.KeepsColimits) (hh : h.KeepsColimits) :
    (d.through h).KeepsColimits := by
  intro _ _ _ _ _ hp
  rw [through_mapCocone d h]
  exact hh (hd hp)

end KeepsColimits

theorem hoEval_mapCone {x : C} (p : DerivedHom ((const I).obj x) X) (i : I) :
    hoEval i (d.mapCone p) = d.map (hoEval i p) := by
  rw [mapCone, HoAction.comp, hoEval_post, hoEval_ho]
  have h : (constComp I x F).inv.app i = 𝟙 (F.obj x) := rfl
  erw [h, ho_id, id_comp]

end Homotopical

end

end OAI.CategoryTheory.DG

/-! ## Tensor on the localized category -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
universe u v
variable {C : Type u} [Category.{v} C] [Relative C] [MonoidalCategory C] [RelativeTensor C]
variable {x x' x'' y y' y'' : C}

set_option backward.isDefEq.respectTransparency false

namespace DerivedHom

/-- Left whiskering. -/
def left (x : C) (g : DerivedHom y y') : DerivedHom (x ⊗ y) (x ⊗ y') :=
  (homotopical_left x).map g

/-- Right whiskering. -/
def right (f : DerivedHom x x') (y : C) : DerivedHom (x ⊗ y) (x' ⊗ y) :=
  (homotopical_right y).map f

lemma left_id (x y : C) : left x (𝟙 (Ho.of y)) = 𝟙 _ := Homotopical.map_id ..

lemma right_id (x y : C) : right (𝟙 (Ho.of x)) y = 𝟙 _ := Homotopical.map_id ..

lemma left_ho (x : C) (g : y ⟶ y') :
    left x (ho g) = ho (x ◁ g) := Homotopical.map_ho ..

lemma right_ho (f : x ⟶ x') (y : C) :
    right (ho f) y = ho (f ▷ y) := Homotopical.map_ho ..

lemma left_comp (x : C) (g : DerivedHom y y') (g' : DerivedHom y' y'') :
    left x (g ≫ g') = left x g ≫ left x g' := Homotopical.map_comp ..

lemma right_comp (f : DerivedHom x x') (f' : DerivedHom x' x'') (y : C) :
    right (f ≫ f') y = right f y ≫ right f' y := Homotopical.map_comp ..

lemma tensor_exchange (f : DerivedHom x x') (g : DerivedHom y y') :
    left x g ≫ right f y' = right f y ≫ left x' g := by
  refine Ho.naturality (homotopical_left x).lift (homotopical_left x').lift (right f) ?_ g
  intro y y' g
  symm
  refine Ho.naturality (homotopical_right y).lift (homotopical_right y').lift
    (fun z => left z (ho g)) ?_ f
  intro x x' f
  change right (ho f) y ≫ left _ (ho g) = left _ (ho g) ≫ right (ho f) _
  rw [left_ho, left_ho, right_ho, right_ho, ← ho_comp, ← ho_comp, whisker_exchange]

/-- Derived tensor product of maps. -/
def tensor (f : DerivedHom x x') (g : DerivedHom y y') : DerivedHom (x ⊗ y) (x' ⊗ y') :=
  right f y ≫ left x' g

lemma tensor_ho (f : x ⟶ x') (g : y ⟶ y') :
    tensor (ho f) (ho g) = ho (f ⊗ₘ g) := by
  rw [tensor, right_ho, left_ho, tensorHom_def, ho_comp]

lemma tensor_id (x y : C) :
    tensor (𝟙 (Ho.of x)) (𝟙 (Ho.of y)) = 𝟙 _ := by
  rw [tensor, left_id, right_id, id_comp]

lemma tensor_comp (f : DerivedHom x x') (g : DerivedHom y y') (f' : DerivedHom x' x'')
    (g' : DerivedHom y' y'') :
    tensor (f ≫ f') (g ≫ g') = tensor f g ≫ tensor f' g' := by
  unfold tensor
  rw [right_comp, left_comp, assoc, assoc, ← assoc (left x' g), tensor_exchange, assoc]

variable {z z' : C}

private lemma assoc_naturality_left (f : DerivedHom x x') (y z : C) :
    right (right f y) z ≫ ho (α_ _ y z).hom =
      ho (α_ _ y z).hom ≫ right f (y ⊗ z) := by
  refine Ho.naturality ((homotopical_right y).lift ⋙ (homotopical_right z).lift)
    (homotopical_right (y ⊗ z)).lift (fun a => ho (α_ a y z).hom) ?_ f
  intro a a' h
  change right (right (ho h) y) z ≫ _ = _ ≫ right (ho h) _
  rw [right_ho, right_ho, right_ho, ← ho_comp, ← ho_comp, associator_naturality_left]

private lemma assoc_naturality_middle (x : C) (f : DerivedHom y y') (z : C) :
    right (left x f) z ≫ ho (α_ _ _ _).hom =
      ho (α_ _ _ _).hom ≫ left x (right f z) := by
  refine Ho.naturality ((homotopical_left x).lift ⋙ (homotopical_right z).lift)
    ((homotopical_right z).lift ⋙ (homotopical_left x).lift) (fun b => ho (α_ x b z).hom) ?_ f
  intro b b' h
  change right (left x (ho h)) z ≫ _ = _ ≫ left x (right (ho h) z)
  rw [left_ho, right_ho, right_ho, left_ho, ← ho_comp, ← ho_comp, associator_naturality_middle]

private lemma assoc_naturality_right (x y : C) (f : DerivedHom z z') :
    left (x ⊗ y) f ≫ ho (α_ _ _ _).hom =
      ho (α_ _ _ _).hom ≫ left x (left y f) := by
  refine Ho.naturality (homotopical_left (x ⊗ y)).lift
    ((homotopical_left y).lift ⋙ (homotopical_left x).lift) (fun c => ho (α_ x y c).hom) ?_ f
  intro c c' h
  change left _ (ho h) ≫ _ = _ ≫ left _ (left _ (ho h))
  rw [left_ho, left_ho, left_ho, ← ho_comp, ← ho_comp, associator_naturality_right]

lemma assoc_tensor (f : DerivedHom x x') (g : DerivedHom y y') (h : DerivedHom z z') :
    tensor (tensor f g) h ≫ ho (α_ _ _ _).hom =
      ho (α_ _ _ _).hom ≫ tensor f (tensor g h) := by
  unfold tensor
  rw [right_comp, left_comp]
  simp only [assoc]
  rw [assoc_naturality_right, ← assoc _ (ho _), assoc_naturality_middle, assoc, ← assoc,
      assoc_naturality_left, assoc]

lemma left_unitor (f : DerivedHom x x') :
    left (𝟙_ C) f ≫ ho (λ_ _).hom = ho (λ_ _).hom ≫ f := by
  refine Ho.naturality (homotopical_left (𝟙_ C)).lift (𝟭 _) (fun a => ho (λ_ a).hom) ?_ f
  intro a a' g
  change left _ (ho g) ≫ _ = _ ≫ ho g
  rw [left_ho, ← ho_comp, ← ho_comp, leftUnitor_naturality]

lemma right_unitor (f : DerivedHom x x') :
    right f (𝟙_ C) ≫ ho (ρ_ _).hom = ho (ρ_ _).hom ≫ f := by
  refine Ho.naturality (homotopical_right (𝟙_ C)).lift (𝟭 _) (fun a => ho (ρ_ a).hom) ?_ f
  intro a a' g
  change right (ho g) _ ≫ _ = _ ≫ ho g
  rw [right_ho, ← ho_comp, ← ho_comp, rightUnitor_naturality]

end DerivedHom

namespace Ho

scoped instance monoidal : MonoidalCategory (Ho C) where
  tensorObj a b := of (a.obj ⊗ b.obj)
  tensorUnit := of (𝟙_ C)
  whiskerLeft x _ _ g := DerivedHom.left x.obj g
  whiskerRight f y := DerivedHom.right f y.obj
  tensorHom f g := DerivedHom.tensor f g
  leftUnitor x := (localizationFunctor C).mapIso (λ_ x.obj)
  rightUnitor x := (localizationFunctor C).mapIso (ρ_ x.obj)
  associator x y z := (localizationFunctor C).mapIso (α_ x.obj y.obj z.obj)

  tensorHom_def _ _ := rfl
  id_tensorHom_id x y := DerivedHom.tensor_id x.obj y.obj
  tensorHom_comp_tensorHom f g f' g' := (DerivedHom.tensor_comp f g f' g').symm
  whiskerLeft_id x y := DerivedHom.left_id x.obj y.obj
  id_whiskerRight x y := DerivedHom.right_id x.obj y.obj
  associator_naturality f g h := DerivedHom.assoc_tensor f g h
  leftUnitor_naturality f := DerivedHom.left_unitor f
  rightUnitor_naturality f := DerivedHom.right_unitor f
  pentagon w x y z := by
    change DerivedHom.right (ho (α_ w.obj x.obj y.obj).hom) z.obj ≫
      ho (α_ _ _ _).hom ≫ DerivedHom.left _ (ho (α_ _ _ _).hom)
        = ho (α_ _ _ _).hom ≫ ho (α_ _ _ _).hom
    rw [DerivedHom.right_ho, DerivedHom.left_ho, ← ho_comp, ← ho_comp, ← ho_comp, pentagon]
  triangle x y := by
    change ho (α_ x.obj _ y.obj).hom ≫ DerivedHom.left _ (ho (λ_ _).hom) =
      DerivedHom.right (ho (ρ_ _).hom) _
    rw [DerivedHom.left_ho, DerivedHom.right_ho, ← ho_comp, triangle]

open BraidedCategory

scoped instance [BraidedCategory C] : BraidedCategory (Ho C) where
  braiding x y := (localizationFunctor C).mapIso (β_ x.obj y.obj)
  braiding_naturality_right x _ _ f := by
    refine Ho.naturality (homotopical_left x.obj).lift (homotopical_right x.obj).lift
      (fun b => ho (β_ x.obj b).hom) ?_ f
    intro y y' g
    change DerivedHom.left _ (ho g) ≫ _ = _ ≫ DerivedHom.right (ho g) _
    rw [DerivedHom.left_ho, DerivedHom.right_ho, ← ho_comp, ← ho_comp, braiding_naturality_right]
  braiding_naturality_left f z := by
    refine Ho.naturality (homotopical_right z.obj).lift (homotopical_left z.obj).lift
      (fun b => ho (β_ b z.obj).hom) ?_ f
    intro x x' g
    change DerivedHom.right (ho g) _ ≫ _ = _ ≫ DerivedHom.left _ (ho g)
    rw [DerivedHom.right_ho, DerivedHom.left_ho, ← ho_comp, ← ho_comp, braiding_naturality_left]
  hexagon_forward x y z := by
    change ho (α_ x.obj y.obj z.obj).hom ≫ ho (β_ _ _).hom ≫ ho (α_ _ _ _).hom =
      DerivedHom.right (ho (β_ _ _).hom) _ ≫ ho (α_ _ _ _).hom ≫ DerivedHom.left _ (ho (β_ _ _).hom)
    rw [DerivedHom.left_ho, DerivedHom.right_ho]
    simp only [← ho_comp, hexagon_forward]

  hexagon_reverse x y z := by
    change ho (α_ x.obj y.obj z.obj).inv ≫ ho (β_ _ _).hom ≫ ho (α_ _ _ _).inv =
      DerivedHom.left _ (ho (β_ _ _).hom) ≫ ho (α_ _ _ _).inv ≫ DerivedHom.right (ho (β_ _ _).hom) _
    rw [DerivedHom.left_ho, DerivedHom.right_ho]
    simp only [← ho_comp, hexagon_reverse]

scoped instance [SymmetricCategory C] : SymmetricCategory (Ho C) where
  symmetry x y := by
    change ho (β_ x.obj y.obj).hom ≫ ho (β_ _ _).hom = 𝟙 _
    rw [← ho_comp, SymmetricCategory.symmetry, ho_id]

private def coreDown : (localizationFunctor C).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left f x := by
    rw [Iso.refl_hom, Iso.refl_hom, id_comp, comp_id]
    exact DerivedHom.right_ho f x
  μIso_hom_natural_right x f := by
    rw [Iso.refl_hom, Iso.refl_hom, id_comp, comp_id]
    exact DerivedHom.left_ho x f
  associativity x y z := by
    rw [Iso.refl_hom, Iso.refl_hom, Iso.refl_hom, Iso.refl_hom,
      whiskerLeft_id, id_whiskerRight, id_comp, id_comp, id_comp]
    exact (comp_id _).symm
  left_unitality x := by
    rw [Iso.refl_hom, Iso.refl_hom, id_whiskerRight, id_comp, id_comp]
    rfl
  right_unitality x := by
    rw [Iso.refl_hom, Iso.refl_hom, whiskerLeft_id, id_comp, id_comp]
    rfl

scoped instance : (localizationFunctor C).Monoidal := coreDown.toMonoidal
scoped instance [BraidedCategory C] : (localizationFunctor C).Braided where
  braided x y := by
    change (𝟙 _ ≫ ho (β_ x y).hom) = (ho (β_ x y).hom ≫ 𝟙 _)
    rw [id_comp, comp_id]

universe u' v'
variable {D : Type u'} [Category.{v'} D] [Relative D] [MonoidalCategory D] [RelativeTensor D]
variable {F : C ⥤ D} (d : Homotopical F)

open Functor.Monoidal Functor.LaxMonoidal

private def coreLift [F.Monoidal] : d.lift.CoreMonoidal where
  εIso := (localizationFunctor D).mapIso (εIso F)
  μIso x y := (localizationFunctor D).mapIso (μIso F x.obj y.obj)
  μIso_hom_natural_left f y := by
    refine Ho.naturality (d.lift ⋙ (homotopical_right (F.obj y.obj)).lift)
      ((homotopical_right y.obj).lift ⋙ d.lift) (fun x => ho (μ F x y.obj)) ?_ f
    intro x x' g
    change DerivedHom.right (d.map (ho g)) (F.obj y.obj) ≫ _ =
      _ ≫ d.map (DerivedHom.right (ho g) y.obj)
    rw [Homotopical.map_ho, DerivedHom.right_ho, DerivedHom.right_ho, Homotopical.map_ho, ← ho_comp,
        ← ho_comp, μ_natural_left]
  μIso_hom_natural_right x f := by
    refine Ho.naturality (d.lift ⋙ (homotopical_left (F.obj x.obj)).lift)
      ((homotopical_left x.obj).lift ⋙ d.lift) (fun y => ho (μ F x.obj y)) ?_ f
    intro y y' g
    change DerivedHom.left (F.obj x.obj) (d.map (ho g)) ≫ _ =
      _ ≫ d.map (DerivedHom.left x.obj (ho g))
    rw [Homotopical.map_ho, DerivedHom.left_ho, DerivedHom.left_ho, Homotopical.map_ho, ← ho_comp,
        ← ho_comp, μ_natural_right]

  associativity x y z := by
    change DerivedHom.right (ho (μ F x.obj y.obj)) (F.obj z.obj) ≫ ho (μ F _ _) ≫
      d.map (ho (α_ _ _ _).hom) =
      ho (α_ _ _ _).hom ≫ DerivedHom.left _ (ho (μ F _ _)) ≫ ho (μ F _ _)
    rw [DerivedHom.right_ho, Homotopical.map_ho, DerivedHom.left_ho]
    simp only [← ho_comp, associativity]
  left_unitality x := by
    change ho (λ_ _).hom = DerivedHom.right (ho (ε F)) (F.obj x.obj) ≫ ho (μ F _ _) ≫
      d.map (ho (λ_ _).hom)
    rw [DerivedHom.right_ho, Homotopical.map_ho, ← ho_comp, ← ho_comp, ← left_unitality]
  right_unitality x := by
    change ho (ρ_ _).hom = DerivedHom.left (F.obj x.obj) (ho (ε F)) ≫ ho (μ F _ _) ≫
      d.map (ho (ρ_ _).hom)
    rw [DerivedHom.left_ho, Homotopical.map_ho, ← ho_comp, ← ho_comp, ← right_unitality]

scoped instance [F.Monoidal] : d.lift.Monoidal :=
  (coreLift d).toMonoidal

scoped instance [BraidedCategory C] [BraidedCategory D]
    [F.Braided] : d.lift.Braided where
  braided x y := by
    change ho (μ F x.obj y.obj) ≫ d.map (ho (β_ _ _).hom) =
      ho (β_ _ _).hom ≫ ho (μ F _ _)
    rw [Homotopical.map_ho, ← ho_comp, ← ho_comp, Functor.LaxBraided.braided]

end Ho

open scoped Ho

lemma DerivedHom.tensor_isIso (f : DerivedHom x x') (g : DerivedHom y y') [IsIso f] [IsIso g] :
    IsIso (DerivedHom.tensor f g) :=
  inferInstanceAs (IsIso (f ⊗ₘ g))

end

end OAI.CategoryTheory.DG
