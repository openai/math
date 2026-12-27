module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.UltraDefs

/-!
# Rank ultralimits: descent
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra

open _root_.CategoryTheory CategoryTheory Limits
open Filter
open scoped ENNReal Topology

universe w v u

variable {I : Type w} {C : I → Type u}
variable [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]
variable (U : Ultra C)

variable {D : Type*} [Category* D]

section UL
variable (F : U.Bdd ⥤ D) (h : U.bddLen.null.isoModSerre.IsInvertedBy F)

abbrev descImpl :=
  StrictLocalization.lift U.Q U.Q_obj_bijective F h
    (fun X => F.obj X.family) (fun _ => rfl)

/-- Descent to the quotient. -/
@[instance_reducible]
def desc : U.UL ⥤ D where
  obj X := F.obj X.family
  map := (U.descImpl F h).map
  map_id := (U.descImpl F h).map_id
  map_comp := (U.descImpl F h).map_comp

lemma desc_obj (X : U.UL) : (U.desc F h).obj X = F.obj X.family := rfl

lemma Q_desc : U.Q ⋙ U.desc F h = F :=
  StrictLocalization.fac U.Q U.Q_obj_bijective F h
    (fun X => F.obj X.family) (fun _ => rfl)

lemma desc_map {X Y : U.Bdd} (f : X ⟶ Y) :
    (U.desc F h).map (U.Q.map f) = F.map f := by
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using!
    (StrictLocalization.lift_map U.Q U.Q_obj_bijective F h
      (fun X => F.obj X.family) (fun _ => rfl) f)

/-- Factorization with identity components. -/
def descIso : U.Q ⋙ U.desc F h ≅ F :=
  StrictLocalization.facIso U.Q U.Q_obj_bijective F h
    (fun X => F.obj X.family) (fun _ => rfl)

lemma descIso_hom_app (X) : (U.descIso F h).hom.app X = 𝟙 (F.obj X) := rfl

lemma descIso_inv_app (X) : (U.descIso F h).inv.app X = 𝟙 (F.obj X) := rfl

lemma desc_arrow (X Y : U.UL) (f : ∀ i, X.rep i ⟶ Y.rep i) :
    (U.desc F h).map (U.arrow X Y f) =
      F.map (show X.family ⟶ Y.family from ⟨f⟩) :=
  U.desc_map F h _

instance [Preadditive D] [F.Additive] : (U.desc F h).Additive := by
  change (U.descImpl F h).Additive
  unfold descImpl
  infer_instance

instance [Abelian D] [PreservesFiniteLimits F] : PreservesFiniteLimits (U.desc F h) := by
  change PreservesFiniteLimits (U.descImpl F h)
  unfold descImpl
  infer_instance

instance [Abelian D] [PreservesFiniteColimits F] : PreservesFiniteColimits (U.desc F h) := by
  change PreservesFiniteColimits (U.descImpl F h)
  unfold descImpl
  infer_instance

/-- To test naturality, suffices to test on assembled arrows. -/
lemma naturality (G H : U.UL ⥤ D)
    (t : ∀ X : U.UL, G.obj X ⟶ H.obj X)
    (ht : ∀ (X Y : U.UL) (f : ∀ i, X.rep i ⟶ Y.rep i),
      G.map (U.arrow X Y f) ≫ t Y = t X ≫ H.map (U.arrow X Y f))
    {X Y : U.UL} (f : X ⟶ Y) :
    G.map f ≫ t Y = t X ≫ H.map f :=
  StrictLocalization.naturality U.Q U.bddLen.null.isoModSerre G H
    (fun X => t (U.Q.obj X))
    (fun {A B} f => ht (U.Q.obj A) (U.Q.obj B) f.hom)
    (X := X.family) (Y := Y.family) f

lemma functor_ext' {G H : U.UL ⥤ D} (e : U.Q ⋙ G = U.Q ⋙ H) : G = H :=
  StrictLocalization.uniq U.Q U.bddLen.null.isoModSerre U.Q_obj_bijective.surjective G H e

lemma functor_ext {G H : U.UL ⥤ D} (e : ∀ X, G.obj X = H.obj X)
    (he : ∀ (X Y : U.UL) (f : ∀ i, X.rep i ⟶ Y.rep i),
      G.map (U.arrow X Y f) =
        eqToHom (e X) ≫ H.map (U.arrow X Y f) ≫ eqToHom (e Y).symm) :
    G = H :=
  U.functor_ext' (CategoryTheory.Functor.ext (fun X => e (U.Q.obj X))
    (fun {X Y} f => he (U.Q.obj X) (U.Q.obj Y) f.hom))

end UL

section Raw
variable (F : (∀ i, C i) ⥤ D) (h : U.piLen.null.isoModSerre.IsInvertedBy F)

abbrev rawDescImpl :=
  StrictLocalization.lift U.rawQ U.rawQ_obj_bijective F h
    (fun X => F.obj X.rep) (fun _ => rfl)

/-- Descent to the quotient. -/
@[instance_reducible]
def rawDesc : U.Raw ⥤ D where
  obj X := F.obj X.rep
  map := (U.rawDescImpl F h).map
  map_id := (U.rawDescImpl F h).map_id
  map_comp := (U.rawDescImpl F h).map_comp

lemma rawDesc_obj (X : U.Raw) : (U.rawDesc F h).obj X = F.obj X.rep := rfl

lemma rawQ_rawDesc : U.rawQ ⋙ U.rawDesc F h = F :=
  StrictLocalization.fac U.rawQ U.rawQ_obj_bijective F h
    (fun X => F.obj X.rep) (fun _ => rfl)

lemma rawDesc_map {X Y : (∀ i, C i)} (f : X ⟶ Y) :
    (U.rawDesc F h).map (U.rawQ.map f) = F.map f := by
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using!
    (StrictLocalization.lift_map U.rawQ U.rawQ_obj_bijective F h
      (fun X => F.obj X.rep) (fun _ => rfl) f)

/-- Factorization with identity components. -/
def rawDescIso : U.rawQ ⋙ U.rawDesc F h ≅ F :=
  StrictLocalization.facIso U.rawQ U.rawQ_obj_bijective F h
    (fun X => F.obj X.rep) (fun _ => rfl)

lemma rawDescIso_hom_app (X) : (U.rawDescIso F h).hom.app X = 𝟙 (F.obj X) := rfl

lemma rawDescIso_inv_app (X) : (U.rawDescIso F h).inv.app X = 𝟙 (F.obj X) := rfl

lemma rawDesc_rawArrow (X Y : U.Raw) (f : ∀ i, X.rep i ⟶ Y.rep i) :
    (U.rawDesc F h).map (U.rawArrow X Y f) =
      F.map (show X.rep ⟶ Y.rep from f) :=
  U.rawDesc_map F h _

instance [Preadditive D] [F.Additive] : (U.rawDesc F h).Additive := by
  change (U.rawDescImpl F h).Additive
  unfold rawDescImpl
  infer_instance

instance [Abelian D] [PreservesFiniteLimits F] : PreservesFiniteLimits (U.rawDesc F h) := by
  change PreservesFiniteLimits (U.rawDescImpl F h)
  unfold rawDescImpl
  infer_instance

instance [Abelian D] [PreservesFiniteColimits F] : PreservesFiniteColimits (U.rawDesc F h) := by
  change PreservesFiniteColimits (U.rawDescImpl F h)
  unfold rawDescImpl
  infer_instance

/-- To test naturality, suffices to test on assembled arrows. -/
lemma raw_naturality (G H : U.Raw ⥤ D)
    (t : ∀ X : U.Raw, G.obj X ⟶ H.obj X)
    (ht : ∀ (X Y : U.Raw) (f : ∀ i, X.rep i ⟶ Y.rep i),
      G.map (U.rawArrow X Y f) ≫ t Y = t X ≫ H.map (U.rawArrow X Y f))
    {X Y : U.Raw} (f : X ⟶ Y) :
    G.map f ≫ t Y = t X ≫ H.map f :=
  StrictLocalization.naturality U.rawQ U.piLen.null.isoModSerre G H
    (fun X => t (U.rawQ.obj X))
    (fun {A B} f => ht (U.rawQ.obj A) (U.rawQ.obj B) f)
    (X := X.rep) (Y := Y.rep) f

lemma raw_functor_ext' {G H : U.Raw ⥤ D} (e : U.rawQ ⋙ G = U.rawQ ⋙ H) : G = H :=
  StrictLocalization.uniq U.rawQ U.piLen.null.isoModSerre U.rawQ_obj_bijective.surjective G H e

lemma raw_functor_ext {G H : U.Raw ⥤ D} (e : ∀ X, G.obj X = H.obj X)
    (he : ∀ (X Y : U.Raw) (f : ∀ i, X.rep i ⟶ Y.rep i),
      G.map (U.rawArrow X Y f) =
        eqToHom (e X) ≫ H.map (U.rawArrow X Y f) ≫ eqToHom (e Y).symm) :
    G = H :=
  U.raw_functor_ext' (CategoryTheory.Functor.ext (fun X => e (U.rawQ.obj X))
    (fun {X Y} f => he (U.rawQ.obj X) (U.rawQ.obj Y) f))

end Raw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra
