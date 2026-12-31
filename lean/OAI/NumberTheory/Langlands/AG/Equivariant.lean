module

public import OAI.NumberTheory.Langlands.AG.WPerfBundle
public import OAI.NumberTheory.Langlands.AG.GD.Arrows
public import OAI.NumberTheory.Langlands.AG.EQC.Basic
import OAI.NumberTheory.Langlands.AG.EQC.Tensor
import OAI.NumberTheory.Langlands.IsBC.AlgebraBasic

/-! # Equivariant modules as diagrams -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory Mesh

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
  {A B : CommAlgCat.{0} k} {x : X A} {y : X B} {φ : A ⟶ B}

abbrev GD.mesh (G : GD X) := G.steps.mesh

namespace EQC
variable (M : EQC G)

def stepMap (a : G.Step φ x y) : M.val.obj x →ₛₗ[ring φ] M.val.obj y :=
  (M.act a.edge).comp (M.val.mapL φ rfl)

lemma stepMap_eq (a : G.Step φ x y) {x'} (e : X.map φ x = x') (v) :
    M.stepMap a v = M.act (a := a.val) (show G.Edge _ x' y from e ▸ a.edge) (M.val.map φ e v) :=
  by subst x'; rfl

def md : MD G.mesh where
  obj := M.val.obj
  map := M.stepMap
  comp := by
    intro A B C φ ψ x y z a b v
    change G.Step _ _ _ at a b
    erw [stepMap_eq _ _ rfl,stepMap_eq _ _ rfl,
      M.map_act ψ a.edge (a.edge.map ψ) rfl rfl rfl, QC.map_map,
      stepMap_eq M (a.trans b) (X.map_comp _ _ _)]
    exact M.act_act _ _ _ rfl _

lemma cart_md : M.md.Cart :=
  fun _ _ _ _ _ a =>
    (IsBC.bijective_iff.mpr (M.act_bij (GD.Step.edge a))).comp (M.val.isBC _ rfl)

lemma md_map_step (e : X.map φ x = y) (v) : M.md.map (G.step e) v = M.val.map φ e v := by
  subst y
  exact M.act_id _

lemma md_map_edge {y : X A} {a} (h : G.Edge a x y) (v) :
    M.md.map h.step v = M.act h v :=
  (M.stepMap_eq h.step (X.map_id x) v).trans (congrArg (M.act h) (M.val.map_id ..))

variable {M} {N : EQC G}

def Hom.md (f : M ⟶ N) : M.md ⟶ N.md where
  app := f.hom.appL
  nat a _ := (congrArg _ (f.hom.naturality _ rfl _).symm).trans (f.app_act (GD.Step.edge a) _).symm

set_option backward.isDefEq.respectTransparency.types false in
def ofMdHom (f : M.md ⟶ N.md) : M ⟶ N where
  hom := {
    app x := f.app x
    app_add _ := map_add _
    app_smul _ := map_smul _
    naturality φ e v := by simpa only [md_map_step] using! (f.nat (G.step e) v).symm
  }
  app_act h v := by simpa only [md_map_edge] using! (f.nat h.step v).symm

lemma md_bijective : Function.Bijective (Hom.md : (M ⟶ N) → _) :=
  ⟨fun _ _ h => congrArg ofMdHom h, fun f => ⟨ofMdHom f, rfl⟩⟩

end EQC

namespace Mesh.MD

variable {M : MD G.mesh}

lemma step_congr (M : MD G.mesh) {φ ψ : A ⟶ B} (a : G.Step φ x y) (b : G.Step ψ x y)
    (e : φ = ψ) (h : a.val = b.val) (v) :
    M.map a v = M.map b v := by
  subst ψ; cases GD.Step.ext h; rfl

lemma map_map_step (M : MD G.mesh) {C} {z : X C} {ψ : B ⟶ C}
    (a : G.Step φ x y) (b : G.Step ψ y z) (v) :
    M.map b (M.map a v) = M.map (a.trans b) v := M.comp ..

def Cart.eqc (h : M.Cart) : EQC G where
  val := {
    obj := M.obj
    map _ e := M.map (G.step e)
    map_add' _ _ := map_add _
    map_smul' _ _ := (M.map _).map_smulₛₗ
    isBC' _ _ := h _
    map_map φ ψ e i v := by
      erw [M.map_map_step]
      apply M.step_congr _ _ rfl _ _
      simp only [GD.step, GD.Step.trans, ← G.id.naturality, GD.id_comp]
    map_id x v := by
      apply (IsBC.bijective_iff.mp (h (G.step (X.map_id x)))).injective
      erw [M.map_map_step]
      apply M.step_congr _ _ (Category.id_comp _) _ _
      simp [GD.step, GD.Step.trans]
  }
  act e := M.map e.step
  act_bij _ := IsBC.bijective_iff.mp (h _)
  act_act a b c e v := by
    erw [M.map_map_step]
    apply M.step_congr _ _ (Category.id_comp _) _ _
    simpa [GD.Edge.step, GD.Step.trans] using e
  map_act φ a b i j e v := by
    change M.map (G.step j) (M.map a.step v) = M.map b.step (M.map (G.step i) v)
    erw [M.map_map_step,M.map_map_step]
    apply M.step_congr _ _ ((Category.id_comp _).trans (Category.comp_id _).symm) _ _
    simpa [GD.step, GD.Edge.step, GD.Step.trans] using e

lemma Cart.eqc_md (h : M.Cart) : h.eqc.md = M := by
  change MD.mk M.obj _ _ = MD.mk M.obj M.map M.comp
  congr 1
  funext A B φ x y a
  change G.Step φ x y at a
  ext v
  refine (M.map_map_step (G.step (φ := φ) rfl) a.edge.step v).trans
    (M.step_congr _ _ (Category.comp_id _) ?_ _)
  simp only [GD.step, GD.Edge.step, GD.Step.trans, ← G.id.naturality, GD.id_comp]

end Mesh.MD
end OAI.NumberTheory.Langlands.AG
