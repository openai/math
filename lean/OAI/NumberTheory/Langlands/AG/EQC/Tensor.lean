module

public import OAI.NumberTheory.Langlands.AG.EQC.Basic
public import OAI.NumberTheory.Langlands.AG.BundTensor

/-! Tensor and dual for equivariant QC -/

@[expose] public section
open CategoryTheory
open scoped TensorProduct

noncomputable section
namespace OAI.NumberTheory.Langlands.AG
variable {k : Type} [CommRing k]
variable {X Y : Space k} {G : GD X} {H : GD Y}

namespace EQC

variable {M N P : EQC G}
variable {A : CommAlgCat.{0} k} {x y : X A} {a : G.arr A}

/-- Action as equivalence -/
def actEquiv (M : EQC G) (h : G.Edge a x y) :
    M.val.obj x ≃ₗ[A] M.val.obj y :=
  LinearEquiv.ofBijective (M.act h) (M.act_bij h)

@[simp] lemma actEquiv_apply (M : EQC G) (h : G.Edge a x y) (m : M.val.obj x) :
    M.actEquiv h m = M.act h m := rfl

@[simp] lemma act_id (M : EQC G) (m : M.val.obj x) :
    M.act (G.edge_id x) m = m := by
  apply (M.act_bij (G.edge_id x)).1
  exact M.act_act _ _ _ (by simp) m

/-- Lift isomorphism -/
def mkIso (e : M.val ≅ N.val)
    (he : ∀ {A} {x y : X A} {a} (h : G.Edge a x y) (v : M.val.obj x),
      e.hom.app y (M.act h v) = N.act h (e.hom.app x v)) :
    M ≅ N where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, fun h v => by
    simpa using congrArg (e.inv.app _) (he h (e.inv.app _ v)).symm⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-- Tensor unit -/
abbrev unit (G : GD X) : EQC G where
  val := QC.unit X
  act _ := LinearMap.id
  act_bij _ := Function.bijective_id
  act_act _ _ _ _ _ := rfl
  map_act _ _ _ _ _ _ _ := rfl

/-- Tensor product -/
@[instance_reducible] def tensor (M N : EQC G) : EQC G where
  val := M.val.tensor N.val
  act h := TensorProduct.map (M.act h) (N.act h)
  act_bij h := (TensorProduct.congr (M.actEquiv h) (N.actEquiv h)).bijective
  act_act h i j e v := by
    induction v using QC.tensor_induction with
    | zero => simp
    | tmul m n =>
      exact congrArg₂ (fun m n => m ⊗ₜ n) (M.act_act h i j e m) (N.act_act h i j e n)
    | add _ _ hv hw => rw [map_add,map_add,map_add,hv,hw]
  map_act φ h h' hx hy e v := by
    induction v using QC.tensor_induction with
    | zero => simp
    | tmul m n =>
      exact congrArg₂ (fun m n => m ⊗ₜ n) (M.map_act φ h h' hx hy e m)
        (N.map_act φ h h' hx hy e n)
    | add _ _ hv hw => simp [hv,hw]

@[simp] lemma tensor_val (M N : EQC G) : (M.tensor N).val = M.val.tensor N.val := rfl

@[simp] lemma tensor_act_tmul (h : G.Edge a x y) (m : M.val.obj x) (n : N.val.obj x) :
    (M.tensor N).act h (m ⊗ₜ n) = M.act h m ⊗ₜ N.act h n := rfl

variable {M' N' : EQC G}

def tensorHom (f : M ⟶ M') (g : N ⟶ N') : M.tensor N ⟶ M'.tensor N' :=
  ⟨QC.tensorHom f.hom g.hom, fun h v => by
    induction v using QC.tensor_induction with
    | zero => simp
    | tmul m n => exact congrArg₂ (fun m n => m ⊗ₜ n) (f.app_act h m) (g.app_act h n)
    | add _ _ hv hw => simp [hv,hw]⟩

def tensorIso (e : M ≅ M') (d : N ≅ N') : M.tensor N ≅ M'.tensor N' :=
  mkIso (QC.tensorIso ((forget _).mapIso e) ((forget _).mapIso d))
    (fun h => (tensorHom e.hom d.hom).app_act h)

/-- Equivariant vector bundle -/
structure Bund (G : GD X) where
  obj : EQC G
  property : obj.val.IsBundle

abbrev Bund.val (E : Bund G) : AG.Bund X := ⟨E.obj.val, E.property⟩

def Bund.pull (E : Bund H) {f : X ⟶ Y} (g : GD.Map G H f) : Bund G :=
  ⟨(EQC.pull g).obj E.obj, E.property.pull f⟩

variable (E : Bund G) (N : EQC G)

def actHom (h : G.Edge a x y) :
    (QC.homObj E.val N.val).obj x ≃ₗ[A] (QC.homObj E.val N.val).obj y :=
  LinearEquiv.arrowCongr (E.obj.actEquiv h) (N.actEquiv h)

lemma happ_actHom (h : G.Edge a x y) (t) (v : E.obj.val.obj x) :
    QC.happ (actHom E N h t) (E.obj.act h v) = N.act h (QC.happ t v) := by
  change N.act h (QC.happ t ((E.obj.actEquiv h).symm (E.obj.actEquiv h v))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- Internal Hom -/
@[instance_reducible] def homObj : EQC G where
  val := QC.homObj E.val N.val
  act h := (actHom E N h).toLinearMap
  act_bij h := (actHom E N h).bijective
  act_act h i j e t := by
    simp only [LinearEquiv.coe_coe]
    refine QC.happ_ext fun v => ?_
    obtain ⟨v,rfl⟩ := (E.obj.act_bij j).2 v
    rw [happ_actHom, ← E.obj.act_act h i j e, happ_actHom, happ_actHom, N.act_act h i j e]
  map_act φ h h' hx hy e t := by
    simp only [LinearEquiv.coe_coe]
    refine show QC.happL _ = QC.happL _ from (E.obj.val.isBC φ hy).ext fun v => ?_
    obtain ⟨v,rfl⟩ := (E.obj.act_bij h).2 v
    rw [QC.happL_apply, QC.happL_apply, QC.mapL_apply]
    erw [QC.happ_map, happ_actHom, E.obj.map_act φ h h' hx hy e, happ_actHom, QC.happ_map,
      N.map_act φ h h' hx hy e]

lemma happ_act (h : G.Edge a x y) (t) (v : E.obj.val.obj x) :
    QC.happ ((homObj E N).act h t) (E.obj.act h v) = N.act h (QC.happ t v) :=
  happ_actHom E N h t v

/-- Dual -/
abbrev dual := homObj E (unit G)

end EQC
end OAI.NumberTheory.Langlands.AG
