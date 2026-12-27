module

public import OAI.NumberTheory.BirchSwinnertonDyer.Presentation

/-!
# Probing pro-objects against constants

To check identities involving maps to constants across the pseudofunctor
`Pro.map`, it's convenient to name the induced map on these Hom-sets. See
also `Pro.obj_hom_ext`, `Pro.natTrans_ext`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.SharedCat.Pro

universe v u
variable {C : Type u} [Category.{v} C] {D : Type*} [Category.{v} D]
    {E : Type*} [Category.{v} E]
    {X Y : Pro C} {A B : C}

section

variable (F : C ⥤ D)

/-- Action of `Pro.map` on maps to constants. -/
@[expose]
def probe (f : X ⟶ Pro.const.obj A) :
    (Pro.map F).obj X ⟶ Pro.const.obj (F.obj A) :=
  (Pro.map F).map f ≫ (mapConstIso F A).hom

theorem probe_id :
    probe F (𝟙 (Pro.const.obj A)) = (mapConstIso F A).hom := by
  simp [probe]

@[reassoc]
theorem map_probe (g : Y ⟶ X) (f : X ⟶ Pro.const.obj A) :
    (Pro.map F).map g ≫ probe F f = probe F (g ≫ f) := by
  simp [probe]

@[reassoc]
theorem probe_map (f : X ⟶ Pro.const.obj A) (g : A ⟶ B) :
    probe F f ≫ Pro.const.map (F.map g) = probe F (f ≫ Pro.const.map g) := by
  simp [probe, mapConstIso_hom_naturality]

theorem probe_ext {Z : Pro D} {f g : Z ⟶ (Pro.map F).obj X}
    (h : ∀ (A : C) (a : X ⟶ Pro.const.obj A), f ≫ probe F a = g ≫ probe F a) :
    f = g := by
  apply obj_hom_ext
  intro A a
  rw [← cancel_mono (mapConstIso F A).hom, Category.assoc, Category.assoc]
  exact h A a

/-- Factor through some probe, by compactness of constants. -/
theorem factors_probe {B : D} (f : (Pro.map F).obj X ⟶ Pro.const.obj B) :
    ∃ (A : C) (a : X ⟶ Pro.const.obj A) (b : F.obj A ⟶ B),
      probe F a ≫ Pro.const.map b = f := by
  obtain ⟨i, g, e⟩ := stage (isLimitOfPreserves (Pro.map F) (presentationIsLimit X)) f
  let A := (presentationF X).obj i
  change (Pro.map F).obj (Pro.const.obj A) ⟶ Pro.const.obj B at g
  exact ⟨A, presentationπ X i, Pro.const.preimage ((mapConstIso F A).inv ≫ g), by
    rw [Pro.const.map_preimage, probe, Category.assoc, Iso.hom_inv_id_assoc]
    exact e⟩

end

@[reassoc]
theorem mapNatTrans_probe {F G : C ⥤ D} (τ : F ⟶ G) (f : X ⟶ Pro.const.obj A) :
    (mapNatTrans τ).app X ≫ probe G f = probe F f ≫ Pro.const.map (τ.app A) := by
  rw [probe, ← (mapNatTrans τ).naturality_assoc, mapNatTrans_const]
  simp [probe]

set_option backward.isDefEq.respectTransparency false in
theorem probe_idFunctor (f : X ⟶ Pro.const.obj A) :
    probe (𝟭 C) f = (mapIdIso C).hom.app X ≫ f := by
  simpa only [probe, mapIdIso_hom_const] using! (mapIdIso C).hom.naturality f

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem mapCompIso_probe (F : C ⥤ D) (G : D ⥤ E) (f : X ⟶ Pro.const.obj A) :
    (mapCompIso F G).hom.app X ≫ probe G (probe F f) = probe (F ⋙ G) f := by
  rw [probe, probe, Functor.map_comp, Category.assoc, ← Functor.comp_map,
    ← (mapCompIso F G).hom.naturality_assoc, mapCompIso_hom_const]
  simp [probe]

/-- Check that a transformation is an isomorphism on constants only. -/
theorem isIso_of_constants {D : Type*} [Category* D] {F G : Pro C ⥤ D}
    [PreservesCofilteredLimitsOfSize.{v, v} F] [PreservesCofilteredLimitsOfSize.{v, v} G]
    (τ : F ⟶ G) (h : ∀ A, IsIso (τ.app (Pro.const.obj A))) : IsIso τ := by
  have : IsIso (Functor.whiskerLeft Pro.const τ) :=
    have : ∀ A, IsIso ((Functor.whiskerLeft Pro.const τ).app A) := h
    NatIso.isIso_of_isIso_app _
  let e := liftNatIso (asIso (Functor.whiskerLeft Pro.const τ))
  have : e.hom = τ := natTrans_ext (by intro A; rw [liftNatIso_hom_app]; rfl)
  rw [← this]
  infer_instance

end BSD.SharedCat.Pro

namespace CategoryTheory.Ind
open _root_.CategoryTheory.Ind

universe v u
variable {C : Type u} [Category.{v} C] {D : Type*} [Category.{v} D]
    {E : Type*} [Category.{v} E]
    {X Y : Ind C} {A B : C}

section

variable (F : C ⥤ D)

/-- Action of `Ind.map` on maps from constants. -/
@[expose]
def probe (f : Ind.yoneda.obj A ⟶ X) :
    Ind.yoneda.obj (F.obj A) ⟶ (Ind.map F).obj X :=
  (mapConstIso F A).inv ≫ (Ind.map F).map f

theorem probe_id :
    probe F (𝟙 (Ind.yoneda.obj A)) = (mapConstIso F A).inv := by
  simp [probe]

@[reassoc]
theorem probe_map (f : Ind.yoneda.obj A ⟶ X) (g : X ⟶ Y) :
    probe F f ≫ (Ind.map F).map g = probe F (f ≫ g) := by
  simp [probe]

@[reassoc]
theorem map_probe (g : A ⟶ B) (f : Ind.yoneda.obj B ⟶ X) :
    Ind.yoneda.map (F.map g) ≫ probe F f = probe F (Ind.yoneda.map g ≫ f) := by
  simp [probe, mapConstIso_inv_naturality_assoc]

theorem probe_ext {Z : Ind D} {f g : (Ind.map F).obj X ⟶ Z}
    (h : ∀ (A : C) (a : Ind.yoneda.obj A ⟶ X), probe F a ≫ f = probe F a ≫ g) :
    f = g := by
  apply obj_hom_ext
  intro A a
  rw [← cancel_epi (mapConstIso F A).inv, ← Category.assoc, ← Category.assoc]
  exact h A a

theorem factors_probe {B : D} (f : Ind.yoneda.obj B ⟶ (Ind.map F).obj X) :
    ∃ (A : C) (a : Ind.yoneda.obj A ⟶ X) (b : B ⟶ F.obj A),
      Ind.yoneda.map b ≫ probe F a = f := by
  obtain ⟨i, g, e⟩ := stage (isColimitOfPreserves (Ind.map F) X.presentationIsColimit) f
  let A := X.presentation.F.obj i
  change Ind.yoneda.obj B ⟶ (Ind.map F).obj (Ind.yoneda.obj A) at g
  exact ⟨A, X.presentationι i, Ind.yoneda.preimage (g ≫ (mapConstIso F A).hom), by
    rw [Ind.yoneda.map_preimage, probe, Category.assoc, Iso.hom_inv_id_assoc]
    exact e⟩

end

@[reassoc]
theorem probe_mapNatTrans {F G : C ⥤ D} (τ : F ⟶ G) (f : Ind.yoneda.obj A ⟶ X) :
    probe F f ≫ (mapNatTrans τ).app X = Ind.yoneda.map (τ.app A) ≫ probe G f := by
  rw [probe, Category.assoc, (mapNatTrans τ).naturality, mapNatTrans_yoneda]
  simp [probe]

theorem probe_idFunctor (f : Ind.yoneda.obj A ⟶ X) :
    probe (𝟭 C) f = f ≫ (mapIdIso C).inv.app X := by
  simpa only [probe, mapIdIso_inv_yoneda] using! ((mapIdIso C).inv.naturality f).symm

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem probe_mapCompIso (F : C ⥤ D) (G : D ⥤ E) (f : Ind.yoneda.obj A ⟶ X) :
    probe (F ⋙ G) f ≫ (mapCompIso F G).hom.app X = probe G (probe F f) := by
  rw [probe, Category.assoc, (mapCompIso F G).hom.naturality, mapCompIso_hom_yoneda]
  simp [probe]

theorem isIso_of_constants {D : Type*} [Category* D] {F G : Ind C ⥤ D}
    [PreservesFilteredColimitsOfSize.{v, v} F] [PreservesFilteredColimitsOfSize.{v, v} G]
    (τ : F ⟶ G) (h : ∀ A, IsIso (τ.app (Ind.yoneda.obj A))) : IsIso τ := by
  have : IsIso (Functor.whiskerLeft Ind.yoneda τ) :=
    have : ∀ A, IsIso ((Functor.whiskerLeft Ind.yoneda τ).app A) := h
    NatIso.isIso_of_isIso_app _
  let e := liftNatIso (asIso (Functor.whiskerLeft Ind.yoneda τ))
  have : e.hom = τ := natTrans_ext (by intro A; rw [liftNatIso_hom_app]; rfl)
  rw [← this]
  infer_instance

end CategoryTheory.Ind

end OAI.NumberTheory.BirchSwinnertonDyer
