module

public import OAI.NumberTheory.Langlands.AG.Bund
public import OAI.NumberTheory.Langlands.AG.QC.Unit
public import OAI.NumberTheory.Langlands.IsBCLinearMap

/-!
# Internal Hom for bundle source

Pointwise. At points we suggest `QC.happ t m` for evaluation; the source
bundle is implicit. The underlying module is definitionally a linear map
space. Using this definition in the form `t m` might require coercions or
type ascriptions and is less amenable to simplification, hence `happ`.

This file includes the basic definitions `homObj` and `dual`. For
tensor-hom adjunction see later files.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC

variable {k : Type} [CommRing k] {X Y : Space k}

/-- Internal hom with bundle source. -/
@[instance_reducible]
def homObj (E : Bund X) (N : QC X) : QC X where
  obj {A} x := ModuleCat.of A (E.obj.obj x →ₗ[A] N.obj x)
  map φ h := (E.obj.isBC φ h).mapHom (N.mapL φ h)
  map_add' φ h := ((E.obj.isBC φ h).mapHom (N.mapL φ h)).map_add
  map_smul' φ h := ((E.obj.isBC φ h).mapHom (N.mapL φ h)).map_smulₛₗ
  map_id x t := by
    refine (E.obj.isBC (𝟙 _) (X.map_id x)).ext fun m => ?_
    rw [IsBC.mapHom_apply]
    simp
  map_map {_ _ _} {x _ z} φ ψ h g t := by
    refine (E.obj.isBC (x := x) (y := z) (φ ≫ ψ) (by rw [X.map_comp, h, g])).ext fun m => ?_
    rw [IsBC.mapHom_apply]
    nth_rw 1 [mapL_apply, ← E.obj.map_map φ ψ h g]
    erw [IsBC.mapHom_apply, IsBC.mapHom_apply]
    simp
  isBC' φ h := (E.obj.isBC φ h).linearMap (N.isBC φ h) (E.property _)

/-- Dual of a bundle (as a quasi-coherent module). -/
abbrev dual (E : Bund X) : QC X := homObj E (unit X)

variable {E : Bund X} {N : QC X} {A B : CommAlgCat.{0} k} {x : X A} {y : X B}

lemma homObj_obj (E : Bund X) (N : QC X) (x : X A) :
    (homObj E N).obj x = ModuleCat.of A (E.obj.obj x →ₗ[A] N.obj x) := rfl

lemma pull_homObj (f : Y ⟶ X) (E : Bund X) (N : QC X) :
    (pull f).obj (homObj E N) = homObj ((Bund.pull f).obj E) ((pull f).obj N) := rfl

lemma pull_dual (f : Y ⟶ X) (E : Bund X) :
    (pull f).obj (dual E) = dual ((Bund.pull f).obj E) := rfl

/-- Application of an internal hom element as linear map. -/
abbrev happL (t : (homObj E N).obj x) : E.obj.obj x →ₗ[A] N.obj x := t

/-- Application of an internal hom element. -/
def happ (t : (homObj E N).obj x) (m : E.obj.obj x) : N.obj x :=
  happL t m

lemma happL_apply (t : (homObj E N).obj x) (m : E.obj.obj x) :
    happL t m = happ t m := rfl

lemma happ_ext {t u : (homObj E N).obj x} (h : ∀ m, happ t m = happ u m) : t = u :=
  LinearMap.ext h

@[simp] lemma happ_map (φ : A ⟶ B) (h : X.map φ x = y)
    (t : (homObj E N).obj x) (m : E.obj.obj x) :
    happ ((homObj E N).map φ h t) (E.obj.map φ h m) = N.map φ h (happ t m) :=
  (E.obj.isBC φ h).mapHom_apply (N.mapL φ h) t m

section

variable (t u : (homObj E N).obj x) (m n : E.obj.obj x) (a : A)

@[simp] lemma happ_add : happ t (m + n) = happ t m + happ t n := (happL t).map_add _ _
@[simp] lemma happ_smul : happ t (a • m) = a • happ t m := (happL t).map_smul _ _
@[simp] lemma happ_zero : happ t 0 = 0 := (happL t).map_zero
@[simp] lemma happ_neg : happ t (-m) = - happ t m := (happL t).map_neg _
@[simp] lemma happ_sub : happ t (m - n) = happ t m - happ t n := (happL t).map_sub _ _
@[simp] lemma add_happ : happ (t + u) m = happ t m + happ u m := rfl
@[simp] lemma smul_happ : happ (a • t) m = a • happ t m := rfl
@[simp] lemma zero_happ : happ (0 : (homObj E N).obj x) m = 0 := rfl
@[simp] lemma neg_happ : happ (-t) m = - happ t m := rfl
@[simp] lemma sub_happ : happ (t - u) m = happ t m - happ u m := rfl

end

section

variable {M : QC X}
  (t : ∀ {A} (x : X A), M.obj x →ₗ[A] E.obj.obj x →ₗ[A] N.obj x)
  (ht : ∀ {A B} {x : X A} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y)
    (m : M.obj x) (e : E.obj.obj x),
    t y (M.map φ h m) (E.obj.map φ h e) = N.map φ h (t x m e))

include ht

/-- Construct a morphism to internal Hom from pointwise data. -/
def homObjLift : M ⟶ homObj E N :=
  Hom.mk' t fun φ h m => (E.obj.isBC φ h).ext fun e =>
    (ht φ h m e).trans ((E.obj.isBC φ h).mapHom_apply (N.mapL φ h) (t _ m) e).symm

@[simp] lemma happ_homObjLift (m : M.obj x) (e : E.obj.obj x) :
    happ ((homObjLift t ht).app x m) e = t x m e := rfl

end

end QC

end OAI.NumberTheory.Langlands.AG
