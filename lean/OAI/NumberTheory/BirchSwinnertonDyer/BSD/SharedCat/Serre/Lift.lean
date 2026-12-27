module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Serre.Defs

/-!
# Descent of natural transformations and adjunctions to Serre quotients

Strict on objects. We use `Localization.Construction.lift F h`, also when
descending a functor between two categories to a functor between their
quotients (i.e. take `F ⋙ Q'` for `F`).
-/

@[expose] public section

noncomputable section

universe v v' v'' u u' u''

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Localization.Construction

namespace BSD.SharedCat.Serre

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (P : ObjectProperty C) [P.IsSerreClass]
local notation "W" => P.isoModSerre
local notation "Q" => P.isoModSerre.Q
local notation "Cq" => P.isoModSerre.Localization

variable {D : Type u'} [Category.{v'} D]

/-- To check naturality in a morphism of the Serre quotient it suffices to
check morphisms from upstairs. -/
theorem naturality (F G : Cq ⥤ D)
    (α : ∀ X : C, F.obj ((Q).obj X) ⟶ G.obj ((Q).obj X))
    (h : ∀ {X Y : C} (f : X ⟶ Y),
      F.map ((Q).map f) ≫ α Y = α X ≫ G.map ((Q).map f))
    {X Y : C} (f : (Q).obj X ⟶ (Q).obj Y) :
    F.map f ≫ α Y = α X ≫ G.map f := by
  obtain ⟨_, s, g, hs, he⟩ := exists_roof P f
  have := Localization.inverts Q W s hs
  rw [← cancel_epi (F.map ((Q).map s)), ← Category.assoc, ← F.map_comp, he, h,
    ← Category.assoc, h, Category.assoc, ← G.map_comp, he]

/-- A natural transformation between functors out of the Serre quotient,
defined on the original category. -/
def natTrans (F G : Cq ⥤ D)
    (α : ∀ X : C, F.obj ((Q).obj X) ⟶ G.obj ((Q).obj X))
    (h : ∀ {X Y : C} (f : X ⟶ Y),
      F.map ((Q).map f) ≫ α Y = α X ≫ G.map ((Q).map f)) :
    F ⟶ G where
  app := ind P α
  naturality X Y f := by
    induction X using Serre.ind
    induction Y using Serre.ind
    exact naturality P F G α h f

@[simp] theorem natTrans_app (F G : Cq ⥤ D) (α h) (X : C) :
    (natTrans P F G α h).app ((Q).obj X) = α X := rfl

/-- A natural isomorphism between functors out of the Serre quotient,
defined on the original category. -/
def natIso (F G : Cq ⥤ D)
    (α : ∀ X : C, F.obj ((Q).obj X) ≅ G.obj ((Q).obj X))
    (h : ∀ {X Y : C} (f : X ⟶ Y),
      F.map ((Q).map f) ≫ (α Y).hom = (α X).hom ≫ G.map ((Q).map f)) :
    F ≅ G :=
  NatIso.ofComponents (ind P α) (by
    intro X Y f
    induction X using Serre.ind
    induction Y using Serre.ind
    exact naturality P F G (fun X => (α X).hom) h f)

@[simp] theorem natIso_hom_app (F G : Cq ⥤ D) (α h) (X : C) :
    (natIso P F G α h).hom.app ((Q).obj X) = (α X).hom := rfl

@[simp] theorem natIso_inv_app (F G : Cq ⥤ D) (α h) (X : C) :
    (natIso P F G α h).inv.app ((Q).obj X) = (α X).inv := rfl

section

variable {F G : C ⥤ D}
variable (hF : P.isoModSerre.IsInvertedBy F) (hG : P.isoModSerre.IsInvertedBy G)

/-- Descent of a natural transformation. -/
def liftNatTrans (α : F ⟶ G) : lift F hF ⟶ lift G hG where
  app := ind P α.app
  naturality X Y f := by
    induction X using Serre.ind
    induction Y using Serre.ind
    exact onHom_naturality P F hF G hG α f

theorem liftNatTrans_app (α : F ⟶ G) (X : C) :
    (liftNatTrans P hF hG α).app ((Q).obj X) = α.app X := rfl

/-- Descent of a natural isomorphism. -/
def liftNatIso (α : F ≅ G) : lift F hF ≅ lift G hG where
  hom := liftNatTrans P hF hG α.hom
  inv := liftNatTrans P hG hF α.inv
  hom_inv_id := by
    ext X
    induction X using Serre.ind with | obj X =>
      exact (α.app X).hom_inv_id
  inv_hom_id := by
    ext X
    induction X using Serre.ind with | obj X =>
      exact (α.app X).inv_hom_id

theorem liftNatIso_hom_app (α : F ≅ G) (X : C) :
    (liftNatIso P hF hG α).hom.app ((Q).obj X) = α.hom.app X := rfl

theorem liftNatIso_inv_app (α : F ≅ G) (X : C) :
    (liftNatIso P hF hG α).inv.app ((Q).obj X) = α.inv.app X := rfl

/-- `fac` as a natural isomorphism with identity components. -/
def facIso : Q ⋙ lift F hF ≅ F :=
  NatIso.ofComponents (fun X => Iso.refl (F.obj X)) (by
    intro _ _ f
    change onHom P F hF ((Q).map f) ≫ 𝟙 _ = 𝟙 _ ≫ F.map f
    simp)

theorem facIso_hom_app (X : C) : (facIso P hF).hom.app X = 𝟙 (F.obj X) := rfl

theorem facIso_inv_app (X : C) : (facIso P hF).inv.app X = 𝟙 (F.obj X) := rfl

end

variable [Abelian D] (P' : ObjectProperty D) [P'.IsSerreClass]
local notation "W'" => P'.isoModSerre
local notation "Q'" => P'.isoModSerre.Q
local notation "Dq" => P'.isoModSerre.Localization

open ObjectProperty.SerreClassLocalization

/-- Condition for a functor to descend between quotients. -/
abbrev Descends (F : C ⥤ D) : Prop := (W).IsInvertedBy (F ⋙ Q')

theorem descends_iff (F : C ⥤ D) : Descends P P' F ↔
    ∀ {X Y : C} (f : X ⟶ Y), W f → W' (F.map f) :=
  ⟨fun h _ _ f hf => (isIso_map_iff Q' P' _).mp (h f hf),
    fun h _ _ f hf => (isIso_map_iff Q' P' _).mpr (h f hf)⟩

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

theorem descends_of_exact (F : C ⥤ D)
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (h : ∀ X : C, P X → P' (F.obj X)) : Descends P P' F :=
  inverts_of_kills P (F ⋙ Q') fun X hX => (isZero_obj_iff Q' P' _).mpr (h X hX)

namespace Descends

variable {P P'} {F : C ⥤ D} (h : Descends P P' F)

/-- The descended functor, strict on objects. -/
abbrev lower : Cq ⥤ Dq := lift (F ⋙ Q') h

theorem lower_map {X Y : C} (f : X ⟶ Y) :
    h.lower.map ((Q).map f) = (Q').map (F.map f) :=
  lift_map P _ h f

instance [PreservesFiniteLimits F] : PreservesFiniteLimits h.lower := by
  unfold lower; infer_instance

instance [PreservesFiniteColimits F] : PreservesFiniteColimits h.lower := by
  unfold lower; infer_instance

/-- Identity components. -/
abbrev iso : Q ⋙ h.lower ≅ F ⋙ Q' := facIso P h

variable {X Y Z : C}

/-- The arrow map of `lower`, retyped to avoid rewriting issues. -/
def hom (f : (Q).obj X ⟶ (Q).obj Y) :
    (Q').obj (F.obj X) ⟶ (Q').obj (F.obj Y) :=
  h.lower.map f

@[simp] theorem hom_map (f : X ⟶ Y) : h.hom ((Q).map f) = (Q').map (F.map f) :=
  h.lower_map f

@[simp] theorem hom_id (X : C) : h.hom (𝟙 ((Q).obj X)) = 𝟙 _ :=
  h.lower.map_id _

theorem hom_comp (f : (Q).obj X ⟶ (Q).obj Y) (g : (Q).obj Y ⟶ (Q).obj Z) :
    h.hom (f ≫ g) = h.hom f ≫ h.hom g :=
  h.lower.map_comp f g

theorem id (P : ObjectProperty C) [P.IsSerreClass] : Descends P P (𝟭 _) :=
  (descends_iff ..).mpr fun _ hw => hw

variable {G : C ⥤ D}

/-- Descent of a natural transformation between descending functors. -/
abbrev mapNatTrans (h' : Descends P P' G) (α : F ⟶ G) : h.lower ⟶ h'.lower :=
  liftNatTrans P h h' (Functor.whiskerRight α Q')

/-- Descent of a natural isomorphism between descending functors. -/
abbrev mapNatIso (h' : Descends P P' G) (α : F ≅ G) : h.lower ≅ h'.lower :=
  liftNatIso P h h' (Functor.isoWhiskerRight α Q')

theorem mapNatTrans_app (h' : Descends P P' G) (α : F ⟶ G) (X : C) :
    (h.mapNatTrans h' α).app ((Q).obj X) = (Q').map (α.app X) := rfl

theorem mapNatIso_hom_app (h' : Descends P P' G) (α : F ≅ G) (X : C) :
    (h.mapNatIso h' α).hom.app ((Q).obj X) = (Q').map (α.hom.app X) := rfl

theorem mapNatIso_inv_app (h' : Descends P P' G) (α : F ≅ G) (X : C) :
    (h.mapNatIso h' α).inv.app ((Q).obj X) = (Q').map (α.inv.app X) := rfl

theorem fac : Q ⋙ h.lower = F ⋙ Q' := Localization.Construction.fac _ h

variable (P) in
theorem id_lower : (id P).lower = 𝟭 _ :=
  Localization.Construction.uniq _ _ (id P).fac

theorem id_hom (f : (Q).obj X ⟶ (Q).obj Y) : (id P).hom f = f := by
  have a := Functor.congr_hom (id_lower P) f
  change (id P).hom f = 𝟙 ((Q).obj X) ≫ f ≫ 𝟙 _ at a
  simpa only [Category.comp_id, Category.id_comp] using a

variable {E : Type u''} [Category.{v''} E] [Abelian E]
    {P'' : ObjectProperty E} [P''.IsSerreClass]
    {K : D ⥤ E} (h' : Descends P' P'' K)

include h h' in
theorem comp : Descends P P'' (F ⋙ K) :=
  (descends_iff ..).mpr fun f hf => (descends_iff ..).mp h' _ ((descends_iff ..).mp h f hf)

theorem comp_lower : (h.comp h').lower = h.lower ⋙ h'.lower := by
  apply Localization.Construction.uniq
  rw [fac, ← Functor.assoc, fac, Functor.assoc, Functor.assoc, fac]

theorem comp_hom (f : (Q).obj X ⟶ (Q).obj Y) :
    (h.comp h').hom f = h'.hom (h.hom f) := by
  have a := Functor.congr_hom (h.comp_lower h') f
  change (h.comp h').hom f = 𝟙 _ ≫ h'.hom (h.hom f) ≫ 𝟙 _ at a
  simpa only [Category.comp_id, Category.id_comp] using a

end Descends

variable {P P'} {F : C ⥤ D} {G : D ⥤ C}
variable (hF : Descends P P' F) (hG : Descends P' P G) (adj : F ⊣ G)

/-- An adjunction descends, provided both functors descend. -/
def lowerAdjunction : hF.lower ⊣ hG.lower where
  unit := natTrans P _ _ (fun X => (Q).map (adj.unit.app X)) (by
    intro X Y f
    change (Q).map f ≫ (Q).map (adj.unit.app Y) =
      (Q).map (adj.unit.app X) ≫ hG.hom (hF.hom ((Q).map f))
    erw [hF.hom_map, hG.hom_map, ← (Q).map_comp, ← (Q).map_comp]
    exact congrArg (Q).map (adj.unit.naturality f))
  counit := natTrans P' _ _ (fun Y => (Q').map (adj.counit.app Y)) (by
    intro X Y f
    change hF.hom (hG.hom ((Q').map f)) ≫ (Q').map (adj.counit.app Y) =
      (Q').map (adj.counit.app X) ≫ (Q').map f
    erw [hG.hom_map, hF.hom_map, ← (Q').map_comp, ← (Q').map_comp]
    exact congrArg (Q').map (adj.counit.naturality f))
  left_triangle_components X := by
    induction X using Serre.ind with | obj X =>
      change hF.hom ((Q).map (adj.unit.app X)) ≫ (Q').map (adj.counit.app _) =
        𝟙 ((Q').obj (F.obj X))
      erw [hF.hom_map, ← (Q').map_comp, adj.left_triangle_components]
      exact (Q').map_id _
  right_triangle_components Y := by
    induction Y using Serre.ind with | obj Y =>
      change (Q).map (adj.unit.app _) ≫ hG.hom ((Q').map (adj.counit.app Y)) =
        𝟙 ((Q).obj (G.obj Y))
      erw [hG.hom_map, ← (Q).map_comp, adj.right_triangle_components]
      exact (Q).map_id _

theorem lowerAdjunction_unit (X : C) :
    (lowerAdjunction hF hG adj).unit.app ((Q).obj X) = (Q).map (adj.unit.app X) := rfl

theorem lowerAdjunction_counit (Y : D) :
    (lowerAdjunction hF hG adj).counit.app ((Q').obj Y) = (Q').map (adj.counit.app Y) := rfl

theorem lowerAdjunction_homEquiv {X : C} {Y : D} (f : F.obj X ⟶ Y) :
    (lowerAdjunction hF hG adj).homEquiv ((Q).obj X) ((Q').obj Y) ((Q').map f) =
      (Q).map (adj.homEquiv _ _ f) := by
  rw [Adjunction.homEquiv_unit, adj.homEquiv_unit, (Q).map_comp]
  change (Q).map (adj.unit.app X) ≫ hG.hom ((Q').map f) = _
  rw [hG.hom_map]

theorem lowerAdjunction_homEquiv_symm {X : C} {Y : D} (f : X ⟶ G.obj Y) :
    ((lowerAdjunction hF hG adj).homEquiv ((Q).obj X) ((Q').obj Y)).symm ((Q).map f) =
      (Q').map ((adj.homEquiv _ _).symm f) := by
  rw [Adjunction.homEquiv_counit, adj.homEquiv_counit, (Q').map_comp]
  change hF.hom ((Q).map f) ≫ (Q').map (adj.counit.app Y) = _
  rw [hF.hom_map]

end BSD.SharedCat.Serre

end OAI.NumberTheory.BirchSwinnertonDyer
