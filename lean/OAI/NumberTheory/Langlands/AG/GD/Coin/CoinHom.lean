module

public import OAI.NumberTheory.Langlands.AG.Coin
public import OAI.NumberTheory.Langlands.AG.EQC.Dual
public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Coin of a Hom-bundle
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Kronecker Matrix

namespace OAI.NumberTheory.Langlands.AG.GD.Coin

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (c : G.Coin ι) (d : G.Coin κ)

def asBundle : EQC.Bund G := ⟨c.eqc, c.hasRank.isBundle⟩

variable {A B : CommAlgCat.{0} k}

lemma identity_mat (x : X A) : c.mat (G.id.app x) = 1 := by
  have h := c.comp (G.id.app x) (G.id.app x) (by simp)
  rw [G.id_comp] at h
  exact (c.unit _).mul_left_cancel (h.symm.trans (mul_one _).symm)

lemma mat_mul_inv (a : G.arr A) : c.mat a * c.mat (G.inv.app a) = 1 := by
  rw [← c.comp _ _ (by simp), G.inv_comp, identity_mat]

lemma mat_inv_comp (a b : G.arr A) (e) :
    c.mat (G.inv.app (G.comp a b e)) = c.mat (G.inv.app a) * c.mat (G.inv.app b) := by
  apply (c.unit (G.comp a b e)).mul_left_cancel
  rw [mat_mul_inv, c.comp, mul_assoc, ← mul_assoc (c.mat a), mat_mul_inv, one_mul, mat_mul_inv]

lemma unit_kronecker {m : Matrix ι ι A} {n : Matrix κ κ A} (hm : IsUnit m) (hn : IsUnit n) :
    IsUnit (m ⊗ₖ n) := by
  rcases hm with ⟨m,rfl⟩
  rcases hn with ⟨n,rfl⟩
  refine ⟨⟨m.val ⊗ₖ n.val, m.inv ⊗ₖ n.inv, ?_, ?_⟩, rfl⟩
  · rw [← Matrix.mul_kronecker_mul, m.val_inv, n.val_inv, Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul, m.inv_val, n.inv_val, Matrix.one_kronecker_one]

def homCoin : G.Coin (ι × κ) where
  mat a := (c.mat (G.inv.app a))ᵀ ⊗ₖ d.mat a
  map φ a := by
    rw [G.inv.naturality, ← c.map, ← d.map]
    ext
    simp [Matrix.kroneckerMap_apply]
  comp _ _ _ := by rw [mat_inv_comp, d.comp, Matrix.transpose_mul, Matrix.mul_kronecker_mul]
  unit _ := unit_kronecker ((Matrix.isUnit_transpose _).mpr (c.unit _)) (d.unit _)

def readMatrix {x : X A}
    (t : (EQC.homObj c.asBundle d.eqc).val.obj x) : Matrix κ ι A :=
  LinearMap.toMatrix' t

lemma readMatrix_apply {x : X A} (t) (j : κ) (i : ι) :
    c.readMatrix d (x := x) t j i = QC.happ t (Pi.single i (1 : A)) j :=
  LinearMap.toMatrix'_apply ..

def readHom : (EQC.homObj c.asBundle d.eqc).val ⟶ (c.homCoin d).eqc.val where
  app x t := (c.readMatrix d t).vec
  app_add {A} x u v := by
    have h : c.readMatrix d (u+v) = _ :=
      (map_add (LinearMap.toMatrix' (m:=κ) (n:=ι) (R:=A)) u v)
    rw [h]; rfl
  app_smul {A} x r v := by
    have h : c.readMatrix d (r • v) = _ :=
      (map_smul (LinearMap.toMatrix' (m:=κ) (n:=ι) (R:=A)) r v)
    rw [h]; rfl
  naturality {A B x y} φ h t := by
    funext ⟨i,j⟩
    change c.readMatrix d _ _ _ = φ.hom (c.readMatrix d t j i)
    rw [readMatrix_apply, readMatrix_apply]
    have e : c.asBundle.val.obj.map φ h (Pi.single i (1 : A)) = Pi.single i (1 : B) := by
      funext r
      change φ.hom ((Pi.single i 1 : ι → A) r) = _
      by_cases z : r = i <;> simp [z]
    rw [← e]
    exact congrFun (QC.happ_map φ h t (Pi.single i (1:A))) j

lemma readMatrix_act {x y : X A} {a} (h : G.Edge a x y) (t) :
    c.readMatrix d ((EQC.homObj c.asBundle d.eqc).act h t) =
      d.mat a * c.readMatrix d t * c.mat (G.inv.app a) := by
  let t' := (EQC.homObj c.asBundle d.eqc).act h t
  have e : (show (ι → A) →ₗ[A] κ → A from t').comp ((c.mat a).toLin') =
      (d.mat a).toLin'.comp (show (ι → A) →ₗ[A] κ → A from t) := by
    exact LinearMap.ext (EQC.happ_act _ _ h t)
  have g := congrArg LinearMap.toMatrix' e
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp,
      LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin'] at g
  change c.readMatrix d t' * c.mat a = d.mat a * c.readMatrix d t at g
  rw [← g, Matrix.mul_assoc, c.mat_mul_inv, Matrix.mul_one]

instance : IsIso (c.readHom d) :=
  QC.isIso_of_app_bijective _ (fun A _ => Matrix.vec_bijective.comp (LinearMap.toMatrix' (R:=A) (m:=κ) (n:=ι)).bijective)

def homCoinIso : EQC.homObj c.asBundle d.eqc ≅ (c.homCoin d).eqc :=
  EQC.mkIso (asIso (c.readHom d)) <| by
    intro A x y a h t
    change (c.readMatrix d _).vec = ((c.mat _)ᵀ ⊗ₖ d.mat _) *ᵥ (c.readMatrix d t).vec
    rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose, readMatrix_act]

end OAI.NumberTheory.Langlands.AG.GD.Coin
