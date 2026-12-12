import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import OAI.CategoryTheory.DG.ParameterizedKan

/-!
Tensor products of derived cocones give cocones over product indexing categories.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

open MonoidalCategory

variable [MonoidalCategory C] [RelativeTensor C]
variable {X X' Y Y' : J ⥤ C} {x y : C}

theorem ContinuousTensor.right [ContinuousTensor C] [BraidedCategory C]
    (y : C) : (homotopical_right y).KeepsColimits :=
  (Homotopical.KeepsColimits.transform_iff (homotopical_left y) (homotopical_right y)
    (BraidedCategory.tensorLeftIsoTensorRight y).hom (WeakEq.iso _)).mp (ContinuousTensor.left y)

instance : RelativeTensor (J ⥤ C) where
  tensor f g j := (f j).tensor (g j)

theorem res_right (j : I ⥤ J) (f : DerivedHom X X') (Y : J ⥤ C) :
    res j (DerivedHom.right f Y) = DerivedHom.right (res j f) (j ⋙ Y) :=
  HoAction.same ((homotopical_right Y).hoAction.trans (res j))
    ((res j).trans (homotopical_right (j ⋙ Y)).hoAction)
    (by
      intro _ _ a
      rw [HoAction.trans_apply, HoAction.trans_apply,
        Homotopical.hoAction_apply, Homotopical.hoAction_apply,
        Homotopical.map_ho, res_ho, res_ho, Homotopical.map_ho]
      rfl) f

theorem res_left (j : I ⥤ J) (f : DerivedHom X X') (Y : J ⥤ C) :
    res j (DerivedHom.left Y f) = DerivedHom.left (j ⋙ Y) (res j f) :=
  HoAction.same ((homotopical_left Y).hoAction.trans (res j))
    ((res j).trans (homotopical_left (j ⋙ Y)).hoAction)
    (by
      intro _ _ a
      rw [HoAction.trans_apply, HoAction.trans_apply,
        Homotopical.hoAction_apply, Homotopical.hoAction_apply,
        Homotopical.map_ho, res_ho, res_ho, Homotopical.map_ho]
      rfl) f

theorem res_tensor (j : I ⥤ J) (f : DerivedHom X X') (g : DerivedHom Y Y') :
    res j (f.tensor g) = DerivedHom.tensor (res j f) (res j g) := by
  erw [DerivedHom.tensor, HoAction.comp, res_right, res_left]; rfl

omit [Relative C] [RelativeTensor C] in
def tensorConstIso (J : Type) [SmallCategory J] (x y : C) :
    (const J).obj x ⊗ (const J).obj y ≅ (const J).obj (x ⊗ y) :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (by intros; exact ((comp_id _).trans (id_tensorHom_id x y)).trans (id_comp _).symm)

section
variable (p : DerivedHom X ((const J).obj x)) (q : DerivedHom Y ((const J).obj y))

def tensorCocone : DerivedHom (X ⊗ Y) ((const J).obj (x ⊗ y)) :=
  p.tensor q ≫ ho (tensorConstIso J x y).hom

theorem tensorCocone_ho
    (p : X ⟶ (const J).obj x) (q : Y ⟶ (const J).obj y) :
    tensorCocone (ho p) (ho q) = ho ((p ⊗ₘ q) ≫ (tensorConstIso J x y).hom) := by
  rw [tensorCocone, DerivedHom.tensor_ho, ho_comp]

theorem tensorCocone_pre (f : DerivedHom X' X) (g : DerivedHom Y' Y) :
    tensorCocone (f ≫ p) (g ≫ q) = f.tensor g ≫ tensorCocone p q := by
  rw [tensorCocone, tensorCocone, DerivedHom.tensor_comp, assoc]

theorem res_tensorCocone (u : I ⥤ J) :
    res u (tensorCocone p q) = tensorCocone (res u p) (res u q) := by
  erw [tensorCocone, HoAction.comp, res_tensor, res_ho]
  rfl

end

omit [Relative C] [RelativeTensor C] in
def tensorRightIso (X : J ⥤ C) (y : C) :
    X ⊗ (const J).obj y ≅ X ⋙ tensorRight y :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (by intros; exact ((comp_id _).trans (tensorHom_id ..)).trans (id_comp _).symm)

theorem tensor_right_square (f : DerivedHom X X') (y : C) :
    DerivedHom.right f ((const J).obj y) ≫ ho (tensorRightIso X' y).hom =
      ho (tensorRightIso X y).hom ≫ (homotopical_right y).post f :=
  HoAction.natural (homotopical_right ((const J).obj y)).hoAction
    (homotopical_right y).post (fun Z => ho (tensorRightIso Z y).hom)
    (by
      intro A B a
      rw [Homotopical.hoAction_apply, Homotopical.map_ho, Homotopical.post_ho, ← ho_comp, ← ho_comp]
      congr 1
      ext j
      exact (comp_id _).trans (id_comp _).symm) f

theorem tensor_rightCocone (p : DerivedHom X ((const J).obj x)) (y : C) :
    tensorCocone p (𝟙 (Ho.of ((const J).obj y))) =
      ho (tensorRightIso X y).hom ≫ (homotopical_right y).mapCocone p := by
  rw [tensorCocone, DerivedHom.tensor, DerivedHom.left_id, comp_id, Homotopical.mapCocone,
      ← assoc, ← tensor_right_square, assoc, ← ho_comp]
  congr 2
  ext j
  exact (comp_id _).symm

theorem IsHocolim.tensor_right [ContinuousTensor C] [BraidedCategory C]
    {p : DerivedHom X ((const J).obj x)} (hp : IsHocolim p)
    (q : DerivedHom Y ((const J).obj y)) [IsIso q] :
    IsHocolim (tensorCocone p q) := by
  rw [← id_comp p, ← comp_id q, tensorCocone_pre, tensor_rightCocone]
  have := (WeakEq.iso (tensorRightIso X y).hom).isIso
  have := DerivedHom.tensor_isIso (𝟙 (Ho.of X)) q
  exact ((ContinuousTensor.right y hp).pre _).pre _

omit [Relative C] [RelativeTensor C] in
def tensorLeftIso (X : J ⥤ C) (y : C) :
    (const J).obj y ⊗ X ≅ X ⋙ tensorLeft y :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (by intros; exact ((comp_id _).trans (id_tensorHom ..)).trans (id_comp _).symm)

theorem tensor_left_square (f : DerivedHom X X') (y : C) :
    DerivedHom.left ((const J).obj y) f ≫ ho (tensorLeftIso X' y).hom =
      ho (tensorLeftIso X y).hom ≫ (homotopical_left y).post f :=
  HoAction.natural (homotopical_left ((const J).obj y)).hoAction
    (homotopical_left y).post (fun Z => ho (tensorLeftIso Z y).hom)
    (by
      intro A B a
      rw [Homotopical.hoAction_apply, Homotopical.map_ho, Homotopical.post_ho, ← ho_comp, ← ho_comp]
      congr 1
      ext j
      exact (comp_id _).trans (id_comp _).symm) f

theorem tensor_leftCocone (p : DerivedHom X ((const J).obj x)) (y : C) :
    tensorCocone (𝟙 (Ho.of ((const J).obj y))) p =
      ho (tensorLeftIso X y).hom ≫ (homotopical_left y).mapCocone p := by
  rw [tensorCocone, DerivedHom.tensor, DerivedHom.right_id, id_comp, Homotopical.mapCocone,
      ← assoc, ← tensor_left_square, assoc, ← ho_comp]
  congr 2
  ext j
  exact (comp_id _).symm

theorem IsHocolim.tensor_left [ContinuousTensor C]
    {p : DerivedHom X ((const J).obj x)} (hp : IsHocolim p)
    (q : DerivedHom Y ((const J).obj y)) [IsIso q] :
    IsHocolim (tensorCocone q p) := by
  rw [← id_comp p, ← comp_id q, tensorCocone_pre, tensor_leftCocone]
  have := (WeakEq.iso (tensorLeftIso X y).hom).isIso
  have := DerivedHom.tensor_isIso q (𝟙 (Ho.of X))
  exact ((ContinuousTensor.left y hp).pre _).pre _

theorem leftAt_tensor (u : I ⥤ J)
    {A B : I ⥤ C} (f : DerivedHom A (u ⋙ X)) (g : DerivedHom B (u ⋙ Y)) (j : J) :
    leftAt u (Y := X ⊗ Y) (f.tensor g) j =
      tensorCocone (leftAt u f j) (leftAt u g j) := by
  erw [leftAt, leftAt, leftAt, res_tensor, tensorCocone_pre, tensorCocone_ho]
  congr 2
  ext k
  exact (comp_id _).symm

private def extTest (i : I) : J ⥤ CostructuredArrow (CategoryTheory.Prod.snd J I) i where
  obj j := CostructuredArrow.mk (Y := (j, i)) (𝟙 i)
  map f := CostructuredArrow.homMk ((Prod.sectL J i).map f) (comp_id _)
  map_id _ := CostructuredArrow.hom_ext _ _ rfl
  map_comp _ _ := CostructuredArrow.hom_ext _ _ ((Prod.sectL J i).map_comp ..)

private def extAdj (i : I) :
    CostructuredArrow.proj _ _ ⋙ CategoryTheory.Prod.fst J I ⊣ extTest i :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun x _ =>
        { toFun := fun f => CostructuredArrow.homMk (f, x.hom) (comp_id _)
          invFun := fun g => g.left.1
          left_inv := fun _ => rfl
          right_inv := fun g => CostructuredArrow.hom_ext _ _
            (Prod.hom_ext rfl ((CostructuredArrow.w g).symm.trans (comp_id _))) }
      homEquiv_naturality_left_symm := by intros; rfl
      homEquiv_naturality_right := by
        intros
        exact CostructuredArrow.hom_ext _ _ (Prod.hom_ext rfl (comp_id _).symm) }

variable [ExtendsLeft C] [PointwiseConservative C] [ContinuousTensor C] [BraidedCategory C]

theorem IsHocolim.external_lan {p : DerivedHom X ((const J).obj x)}
    (hp : IsHocolim p) (Z : K ⥤ C) :
    IsLan (CategoryTheory.Prod.snd J K) (Y := (const K).obj x ⊗ Z)
      (DerivedHom.tensor (res (CategoryTheory.Prod.fst J K) p)
        (𝟙 (Ho.of (CategoryTheory.Prod.snd J K ⋙ Z)))) := by
  let u := CategoryTheory.Prod.snd J K
  rw [isLan_iff]
  intro k
  rw [leftAt_tensor (X := (const K).obj x) (Y := Z)]
  rw [← (PreservesHocolim.of_adjunction (extAdj k) _).cocone_iff, res_tensorCocone]
  have l : res (extTest k)
      (leftAt u (Y := (const K).obj x) (res (CategoryTheory.Prod.fst J K) p) k) = p := by
    rw [leftAt, HoAction.comp, ← res_comp, ← res_comp, res_ho]
    change res (𝟭 _) p ≫ ho (𝟙 _) = p
    rw [res_id, ho_id, comp_id]
  have r : res (extTest k)
      (leftAt u (Y := Z) (𝟙 _) k) = ho (constComp J k Z).hom := by
    rw [leftAt, HoAction.id, id_comp, res_ho]
    congr 1
    ext j
    exact Z.map_id k
  erw [l, r]
  have := (WeakEq.iso (constComp J k Z).hom).isIso
  exact hp.tensor_right _

theorem IsHocolim.external {Z : K ⥤ C}
    {p : DerivedHom X ((const J).obj x)} {q : DerivedHom Z ((const K).obj y)}
    (hp : IsHocolim p) (hq : IsHocolim q) :
    IsHocolim (tensorCocone
      (res (CategoryTheory.Prod.fst J K) p)
      (res (CategoryTheory.Prod.snd J K) q)) := by
  have := (hp.external_lan Z).hocolimEquiv.cocone
    (hq.tensor_left (𝟙 (Ho.of ((const K).obj x))))
  erw [res_tensorCocone, ← tensorCocone_pre, HoAction.id, comp_id, id_comp] at this
  exact this

theorem IsHocolim.tensor
    {p : DerivedHom X ((const J).obj x)} {q : DerivedHom Y ((const J).obj y)}
    (hp : IsHocolim p) (hq : IsHocolim q)
    (h : PreservesHocolim (diag J)
      ((CategoryTheory.Prod.fst J J ⋙ X) ⊗ (CategoryTheory.Prod.snd J J ⋙ Y))) :
    IsHocolim (tensorCocone p q) := by
  have := h.cocone (hp.external hq)
  erw [res_tensorCocone, ← res_comp, ← res_comp, res_id, res_id] at this
  exact this

end

end OAI.CategoryTheory.DG
