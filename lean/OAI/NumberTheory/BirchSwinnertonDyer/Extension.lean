module

public import OAI.NumberTheory.BirchSwinnertonDyer.IndBasic
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

/-!
# Extension from a category to its ind-category

* objects coming from the original category are compact;
* natural transformations out of a filtered-colimit-preserving functor
  are the same as natural transformations out of its restriction;
* any functor from the original category to a category with filtered
  colimits extends to a filtered-colimit-preserving functor.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace CategoryTheory.Ind
open _root_.CategoryTheory _root_.CategoryTheory.Ind
open CategoryTheory Limits _root_.CategoryTheory.Functor

universe v u

variable {C : Type u} [Category.{v} C]

private def coresIso (A : C) :
    coyoneda.obj (Opposite.op (Ind.yoneda.obj A)) ≅
      Ind.inclusion C ⋙ (evaluation _ _).obj (Opposite.op A) :=
  NatIso.ofComponents (fun X => X.restrictionIso.app (Opposite.op A)) (by
    intro X Y f
    apply ConcreteCategory.hom_ext
    intro g
    change yonedaEquiv (_ ≫ (Ind.inclusion C).map (g ≫ f) ≫ 𝟙 _) =
      ((Ind.inclusion C).map f).app _ (yonedaEquiv (_ ≫ (Ind.inclusion C).map g ≫ 𝟙 _))
    simp
    rfl)

instance (A : C) :
    PreservesFilteredColimitsOfSize.{v, v}
      (coyoneda.obj (Opposite.op (Ind.yoneda.obj A))) where
  preserves_filtered_colimits _ _ _ := preservesColimitsOfShape_of_natIso (coresIso A).symm

section

variable {I : Type v} [SmallCategory I] [IsFiltered I]
    {F : I ⥤ Ind C} {c : Cocone F}

/-- Factor a map from a constant object through a stage. -/
theorem factors (h : IsColimit c) {A : C} (f : Ind.yoneda.obj A ⟶ c.pt) :
    ∃ i, ∃ g : Ind.yoneda.obj A ⟶ F.obj i, g ≫ c.ι.app i = f :=
  Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (coyoneda.obj (Opposite.op (Ind.yoneda.obj A))) h) f

theorem factors_eq_iff (h : IsColimit c) {A : C} {i j : I}
    (f : Ind.yoneda.obj A ⟶ F.obj i) (g : Ind.yoneda.obj A ⟶ F.obj j) :
    f ≫ c.ι.app i = g ≫ c.ι.app j ↔
      ∃ k, ∃ a : i ⟶ k, ∃ b : j ⟶ k, f ≫ F.map a = g ≫ F.map b :=
  Types.FilteredColimit.isColimit_eq_iff _
    (isColimitOfPreserves (coyoneda.obj (Opposite.op (Ind.yoneda.obj A))) h)

end

/-- A chosen presentation of an ind-object. -/
@[expose]
def presentationCocone (X : Ind C) : Cocone (X.presentation.F ⋙ Ind.yoneda) :=
  (colimit.cocone _).extend X.colimitPresentationCompYoneda.hom

/-- Structure map of the chosen presentation. -/
@[expose]
def presentationι (X : Ind C) (i : X.presentation.I) :
    Ind.yoneda.obj (X.presentation.F.obj i) ⟶ X :=
  X.presentationCocone.ι.app i

@[reassoc]
theorem presentation_w (X : Ind C) {i j : X.presentation.I} (f : i ⟶ j) :
    Ind.yoneda.map (X.presentation.F.map f) ≫ X.presentationι j = X.presentationι i :=
  X.presentationCocone.w f

/-- The chosen presentation is a colimit. -/
def presentationIsColimit (X : Ind C) : IsColimit X.presentationCocone :=
  (colimit.isColimit _).extendIso _

variable {D : Type*} [Category* D]

section

variable (H : Ind C ⥤ D) [PreservesFilteredColimitsOfSize.{v, v} H]

/-- Detect maps out of the value of an extension by precomposing with the
maps on constants. -/
theorem obj_hom_ext {X : Ind C} {Z : D} {f g : H.obj X ⟶ Z}
    (h : ∀ (A : C) (a : Ind.yoneda.obj A ⟶ X), H.map a ≫ f = H.map a ≫ g) :
    f = g :=
  (isColimitOfPreserves H X.presentationIsColimit).hom_ext fun i =>
    h _ (X.presentationCocone.ι.app i)

theorem exists_obj_desc {X : Ind C} {Z : D}
    (a : ∀ (A : C), (Ind.yoneda.obj A ⟶ X) → (H.obj (Ind.yoneda.obj A) ⟶ Z))
    (w : ∀ {A B : C} (f : A ⟶ B) (b : Ind.yoneda.obj B ⟶ X),
      H.map (Ind.yoneda.map f) ≫ a B b = a A (Ind.yoneda.map f ≫ b)) :
    ∃ g : H.obj X ⟶ Z, ∀ A b, H.map b ≫ g = a A b := by
  let c := X.presentationCocone
  let hc : IsColimit (H.mapCocone c) := isColimitOfPreserves H X.presentationIsColimit
  let s : Cocone ((X.presentation.F ⋙ Ind.yoneda) ⋙ H) :=
    Cocone.mk Z
      { app := fun i => a _ (X.presentationι i)
        naturality := by
          intro i j f
          change H.map (Ind.yoneda.map (X.presentation.F.map f)) ≫ a _ (X.presentationι j) =
            a _ (X.presentationι i) ≫ 𝟙 Z
          rw [Category.comp_id, w, presentation_w] }
  let g : H.obj X ⟶ Z := hc.desc s
  have fac (i) : H.map (X.presentationι i) ≫ g = a _ (X.presentationι i) := hc.fac s i
  refine ⟨g, fun A b => ?_⟩
  obtain ⟨i, f, e⟩ := factors X.presentationIsColimit b
  obtain ⟨f, rfl⟩ := Ind.yoneda.map_surjective f
  change Ind.yoneda.map f ≫ X.presentationι i = b at e
  subst b
  rw [Functor.map_comp, Category.assoc, fac, w]

variable {H} {K : Ind C ⥤ D}

theorem natTrans_ext {τ υ : H ⟶ K}
    (h : ∀ A, τ.app (Ind.yoneda.obj A) = υ.app (Ind.yoneda.obj A)) : τ = υ := by
  ext X
  exact obj_hom_ext H fun A a => by rw [τ.naturality, υ.naturality, h]

private theorem exists_natTrans (τ : Ind.yoneda ⋙ H ⟶ Ind.yoneda ⋙ K) :
    ∃ υ : H ⟶ K, ∀ A, υ.app (Ind.yoneda.obj A) = τ.app A := by
  let legs (X : Ind C) (A : C) (a : Ind.yoneda.obj A ⟶ X) :
      H.obj (Ind.yoneda.obj A) ⟶ K.obj X := τ.app A ≫ K.map a
  have w (X : Ind C) {A B : C} (f : A ⟶ B) (b : Ind.yoneda.obj B ⟶ X) :
      H.map (Ind.yoneda.map f) ≫ legs X B b = legs X A (Ind.yoneda.map f ≫ b) := by
    dsimp only [legs]
    erw [K.map_comp, τ.naturality_assoc f]
    rfl
  choose g hg using (fun X => exists_obj_desc H (legs X) (w X))
  have n {X Y} (f : X ⟶ Y) : H.map f ≫ g Y = g X ≫ K.map f := by
    apply obj_hom_ext H
    intro A a
    rw [← Functor.map_comp_assoc, hg, ← Category.assoc, hg]
    dsimp only [legs]
    erw [K.map_comp, Category.assoc]
  refine ⟨⟨g, @n⟩, fun A => ?_⟩
  have := hg _ A (𝟙 _)
  dsimp only [legs] at this
  erw [H.map_id, K.map_id, Category.id_comp, Category.comp_id] at this
  exact this

/-- Natural transformation from restriction to constants. -/
def liftNatTrans (τ : Ind.yoneda ⋙ H ⟶ Ind.yoneda ⋙ K) : H ⟶ K :=
  (exists_natTrans τ).choose

@[simp]
theorem liftNatTrans_app (τ : Ind.yoneda ⋙ H ⟶ Ind.yoneda ⋙ K) (A : C) :
    (liftNatTrans τ).app (Ind.yoneda.obj A) = τ.app A :=
  (exists_natTrans τ).choose_spec A

variable [PreservesFilteredColimitsOfSize.{v, v} K]

/-- Natural isomorphism from restriction to constants. -/
def liftNatIso (e : Ind.yoneda ⋙ H ≅ Ind.yoneda ⋙ K) : H ≅ K where
  hom := liftNatTrans e.hom
  inv := liftNatTrans e.inv
  hom_inv_id := natTrans_ext (by simp)
  inv_hom_id := natTrans_ext (by simp)

@[simp]
theorem liftNatIso_hom_app (e : Ind.yoneda ⋙ H ≅ Ind.yoneda ⋙ K) (A : C) :
    (liftNatIso e).hom.app (Ind.yoneda.obj A) = e.hom.app A :=
  liftNatTrans_app ..

@[simp]
theorem liftNatIso_inv_app (e : Ind.yoneda ⋙ H ≅ Ind.yoneda ⋙ K) (A : C) :
    (liftNatIso e).inv.app (Ind.yoneda.obj A) = e.inv.app A :=
  liftNatTrans_app ..

end

section

/- A pointwise left Kan extension along `Ind.yoneda` preserves filtered
colimits. For `X = colim Xᵢ`, give a map from the extension at `X` by
giving a map for each constant object mapping to `X`. By compactness this
reduces to the same data compatibly for each stage. -/

variable (F : C ⥤ D) (H : Ind C ⥤ D) (η : F ⟶ Ind.yoneda ⋙ H)
  (hp : (LeftExtension.mk H η).IsPointwiseLeftKanExtension)

private def leg {X : Ind C} {A : C} (a : Ind.yoneda.obj A ⟶ X) :
    F.obj A ⟶ H.obj X :=
  η.app A ≫ H.map a

@[reassoc]
private theorem leg_nat {X : Ind C} {A B : C} (f : A ⟶ B)
    (b : Ind.yoneda.obj B ⟶ X) :
    F.map f ≫ leg F H η b = leg F H η (Ind.yoneda.map f ≫ b) := by
  unfold leg
  erw [η.naturality_assoc, H.map_comp]
  rfl

@[reassoc]
private theorem leg_map {X Y : Ind C} {A : C} (a : Ind.yoneda.obj A ⟶ X)
    (f : X ⟶ Y) :
    leg F H η a ≫ H.map f = leg F H η (a ≫ f) := by
  simp [leg]

include hp in
private theorem leg_ext {X : Ind C} {Z : D} {f g : H.obj X ⟶ Z}
    (w : ∀ (A : C) (a : Ind.yoneda.obj A ⟶ X),
      leg F H η a ≫ f = leg F H η a ≫ g) : f = g :=
  IsColimit.hom_ext (hp X) (fun a => w a.left a.hom)

include hp in
private theorem leg_desc {X : Ind C} {Z : D}
    (d : ∀ (A : C), (Ind.yoneda.obj A ⟶ X) → (F.obj A ⟶ Z))
    (w : ∀ {A B : C} (f : A ⟶ B) (b : Ind.yoneda.obj B ⟶ X),
      F.map f ≫ d B b = d A (Ind.yoneda.map f ≫ b)) :
    ∃ g : H.obj X ⟶ Z, ∀ (A : C) (a : Ind.yoneda.obj A ⟶ X),
      leg F H η a ≫ g = d A a := by
  let s : Cocone (CostructuredArrow.proj Ind.yoneda X ⋙ F) :=
    Cocone.mk Z
      { app := fun a => d _ a.hom
        naturality := by
          intro a b f
          change F.map f.left ≫ d _ b.hom = d _ a.hom ≫ 𝟙 Z
          rw [Category.comp_id, w, CostructuredArrow.w] }
  exact ⟨IsColimit.desc (hp X) s, fun A a =>
    IsColimit.fac (hp X) s (CostructuredArrow.mk a)⟩

include hp in
theorem preservesFilteredColimits_of_pointwiseLeftKanExtension :
    PreservesFilteredColimitsOfSize.{v, v} H where
  preserves_filtered_colimits I _ _ := ⟨fun {G} => ⟨by
    intro c hc
    let inc (i : I) : G.obj i ⟶ c.pt := c.ι.app i
    have aux (s : Cocone (G ⋙ H)) :
        ∃ g : H.obj c.pt ⟶ s.pt, ∀ i, H.map (inc i) ≫ g = s.ι.app i := by
      let b (i : I) : H.obj (G.obj i) ⟶ s.pt := s.ι.app i
      have bw {i j : I} (f : i ⟶ j) : H.map (G.map f) ≫ b j = b i := s.w f
      choose i a e using (fun A (x : Ind.yoneda.obj A ⟶ c.pt) => factors hc x)
      let d (A : C) (x : Ind.yoneda.obj A ⟶ c.pt) : F.obj A ⟶ s.pt :=
        leg F H η (a A x) ≫ b (i A x)
      have fac (A : C) (j) (y : Ind.yoneda.obj A ⟶ G.obj j) :
          d A (y ≫ inc j) = leg F H η y ≫ b j := by
        let x := y ≫ inc j
        obtain ⟨k, f, f', h⟩ := (factors_eq_iff hc (a A x) y).mp (e A x)
        change leg F H η (a A x) ≫ b (i A x) = _
        rw [← bw f, ← bw f', leg_map_assoc, leg_map_assoc, h]
      have w {A B} (f : A ⟶ B) (x : Ind.yoneda.obj B ⟶ c.pt) :
          F.map f ≫ d B x = d A (Ind.yoneda.map f ≫ x) := by
        obtain ⟨j, y, hy⟩ := factors hc x
        change y ≫ inc j = x at hy
        subst x
        rw [fac, leg_nat_assoc, ← Category.assoc, fac]
      obtain ⟨g, hg⟩ := leg_desc F H η hp d w
      refine ⟨g, fun j => ?_⟩
      change H.map (inc j) ≫ g = b j
      apply leg_ext F H η hp
      intro A a
      rw [leg_map_assoc, hg, fac]
    choose g hg using aux
    have ext {Z} (f f' : H.obj c.pt ⟶ Z)
        (w : ∀ j, H.map (inc j) ≫ f = H.map (inc j) ≫ f') : f = f' := by
      apply leg_ext F H η hp
      intro A a
      obtain ⟨j, y, hy⟩ := factors hc a
      change y ≫ inc j = a at hy
      subst a
      rw [← leg_map, Category.assoc, Category.assoc, w]
    exact ⟨{ desc := g
             fac := hg
             uniq := fun s m w => ext m (g s) (fun j => (w j).trans (hg s j).symm) }⟩⟩⟩

end

variable [HasFilteredColimitsOfSize.{v, v} D]

instance (F : C ⥤ D) : Ind.yoneda.HasPointwiseLeftKanExtension F := by
  intro X
  let e := (CostructuredArrow.post Ind.yoneda (Ind.inclusion C) X).asEquivalence.trans
    (CostructuredArrow.mapNatIso yonedaCompInclusion)
  exact Functor.Final.hasColimit_of_comp (X.presentation.toCostructuredArrow ⋙ e.inverse)

/-- Extend from `C` to `Ind C` preserving filtered colimits. -/
def extension (F : C ⥤ D) : Ind C ⥤ D :=
  Ind.yoneda.leftKanExtension F

instance (F : C ⥤ D) : PreservesFilteredColimitsOfSize.{v, v} (extension F) :=
  preservesFilteredColimits_of_pointwiseLeftKanExtension _ _ _
    (Ind.yoneda.isPointwiseLeftKanExtensionLeftKanExtensionUnit F)

/-- Restricting the extension to constants. -/
def yonedaCompExtensionIso (F : C ⥤ D) :
    Ind.yoneda ⋙ extension F ≅ F :=
  have : IsIso (Ind.yoneda.leftKanExtensionUnit F) :=
    (Ind.yoneda.isPointwiseLeftKanExtensionLeftKanExtensionUnit F).isIso_hom
  (asIso (Ind.yoneda.leftKanExtensionUnit F)).symm

end CategoryTheory.Ind

namespace BSD.SharedCat.Pro
open _root_.CategoryTheory CategoryTheory Limits Functor

universe v u
variable {C : Type u} [Category.{v} C]
    {D : Type*} [Category* D]


section

variable {H : Pro C ⥤ D} (K : Pro C ⥤ D)
    [PreservesCofilteredLimitsOfSize.{v, v} K]

local instance : PreservesFilteredColimitsOfSize.{v, v} K.rightOp :=
  ⟨fun _ => preservesColimitsOfShape_rightOp _ _⟩

theorem obj_hom_ext {X : Pro C} {Z : D} {f g : Z ⟶ K.obj X}
    (h : ∀ (A : C) (a : X ⟶ Pro.const.obj A), f ≫ K.map a = g ≫ K.map a) :
    f = g :=
  Quiver.Hom.op_inj (Ind.obj_hom_ext K.rightOp (X := X.unop) fun A a =>
    congrArg Quiver.Hom.op (h A.unop a.op))

variable {K}

theorem natTrans_ext {τ υ : H ⟶ K}
    (h : ∀ A, τ.app (Pro.const.obj A) = υ.app (Pro.const.obj A)) : τ = υ := by
  ext X
  exact obj_hom_ext K fun A a => by rw [← τ.naturality, ← υ.naturality, h]

/-- Natural transformation from restriction to constants. -/
def liftNatTrans (τ : Pro.const ⋙ H ⟶ Pro.const ⋙ K) : H ⟶ K :=
  NatTrans.leftOp (Ind.liftNatTrans (H := K.rightOp) (K := H.rightOp) (NatTrans.op τ))

@[simp]
theorem liftNatTrans_app (τ : Pro.const ⋙ H ⟶ Pro.const ⋙ K) (A : C) :
    (liftNatTrans τ).app (Pro.const.obj A) = τ.app A :=
  congrArg Quiver.Hom.unop
    (Ind.liftNatTrans_app (H := K.rightOp) (K := H.rightOp) (NatTrans.op τ) (.op A))

variable [PreservesCofilteredLimitsOfSize.{v, v} H]

/-- Natural isomorphism from restriction to constants. -/
def liftNatIso (e : Pro.const ⋙ H ≅ Pro.const ⋙ K) : H ≅ K where
  hom := liftNatTrans e.hom
  inv := liftNatTrans e.inv
  hom_inv_id := natTrans_ext (by simp)
  inv_hom_id := natTrans_ext (by simp)

@[simp]
theorem liftNatIso_hom_app (e : Pro.const ⋙ H ≅ Pro.const ⋙ K) (A : C) :
    (liftNatIso e).hom.app (Pro.const.obj A) = e.hom.app A :=
  liftNatTrans_app ..

@[simp]
theorem liftNatIso_inv_app (e : Pro.const ⋙ H ≅ Pro.const ⋙ K) (A : C) :
    (liftNatIso e).inv.app (Pro.const.obj A) = e.inv.app A :=
  liftNatTrans_app ..

end

variable [HasCofilteredLimitsOfSize.{v, v} D]

/-- Extend from `C` to `Pro C` preserving cofiltered limits. -/
def extension (F : C ⥤ D) : Pro C ⥤ D :=
  (Ind.extension F.op).leftOp

instance (F : C ⥤ D) : PreservesCofilteredLimitsOfSize.{v, v} (extension F) :=
  ⟨fun _ => preservesLimitsOfShape_leftOp _ _⟩

/-- Restricting the extension to constants. -/
def constCompExtensionIso (F : C ⥤ D) :
    Pro.const ⋙ extension F ≅ F :=
  (NatIso.unop (Ind.yonedaCompExtensionIso F.op)).symm

end BSD.SharedCat.Pro

end OAI.NumberTheory.BirchSwinnertonDyer
