module

public import OAI.NumberTheory.Langlands.AG.QC.Basic
public import Mathlib.LinearAlgebra.Pi

import OAI.NumberTheory.Langlands.IsBCExact

/-! # Finite direct sums of QC modules, pointwise pi -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.QC

variable {k : Type} [CommRing k] {X : Space k}
  {A B : CommAlgCat.{0} k} {x : X A} {y : X B}
  {ι : Type} [Finite ι] {M N : ι → QC X} {P : QC X}

lemma isBC_qsum (M : ι → QC X) (φ : A ⟶ B) (h : X.map φ x = y) :
    IsBC (⟨⟨fun v i => (M i).map φ h (v i), by intros; funext; simp⟩,
      by intros; funext; simp⟩ :
      (∀ i, (M i).obj x) →ₛₗ[(φ.hom : A →+* B)] (∀ i, (M i).obj y)) :=
  IsBC.piMap (fun i => (M i).isBC φ h)

/-- Finite direct sum. -/
@[instance_reducible]
def qsum (M : ι → QC X) : QC X where
  obj {A} x := ModuleCat.of A (∀ i, (M i).obj x)
  map φ h v i := (M i).map φ h (v i)
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp
  map_id := by intros; funext; simp
  map_map := by intros; funext; simp
  isBC' φ h := isBC_qsum M φ h

@[simp] lemma qsum_map (φ : A ⟶ B) (h : X.map φ x = y) (v : (qsum M).obj x) (i) :
    (qsum M).map φ h v i = (M i).map φ h (v i) := rfl

def sumProj (M : ι → QC X) (i) : qsum M ⟶ M i :=
  Hom.mk' (fun _ => LinearMap.proj i) (fun _ _ _ => rfl)

open Classical in
def incl (M : ι → QC X) (i) : M i ⟶ qsum M :=
  Hom.mk' (fun x => LinearMap.single _ (fun j => (M j).obj x) i) fun {_ _ x y} φ h v => by
    funext j
    change (Pi.single i _ : ∀ j, (M j).obj y) j =
      (M j).map φ h ((Pi.single i v : ∀ j, (M j).obj x) j)
    obtain rfl | hne := eq_or_ne j i
    · simp
    · simp [hne]

def sumLift (f : ∀ i, P ⟶ M i) : P ⟶ qsum M :=
  Hom.mk' (fun x => LinearMap.pi (fun i => (f i).appL x)) fun φ h v =>
    funext fun i => (f i).naturality φ h v

def sumDesc (f : ∀ i, M i ⟶ P) : qsum M ⟶ P := by
  letI := Fintype.ofFinite ι
  exact Hom.mk'
    (fun x => ∑ i, ((f i).appL x).comp (LinearMap.proj i)) fun φ h v => by
      rw [LinearMap.sum_apply, LinearMap.sum_apply]
      change _ = P.mapL φ h _
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => (f i).naturality φ h (v i))

def qsumHom (f : ∀ i, M i ⟶ N i) : qsum M ⟶ qsum N :=
  sumLift fun i => sumProj M i ≫ f i

@[simp] lemma sumProj_app (i) (v) : (sumProj M i).app x v = v i := rfl

lemma incl_app [d : DecidableEq ι] (i) (v) :
    (incl M i).app x v = Pi.single i v := by
  obtain rfl : d = Classical.typeDecidableEq _ := Subsingleton.elim ..
  rfl

@[simp] lemma sumLift_app (f : ∀ i, P ⟶ M i) (v) (i) :
    (sumLift f).app x v i = (f i).app x v := rfl

lemma sumDesc_app [d : Fintype ι] (f : ∀ i, M i ⟶ P) (v) :
    (sumDesc f).app x v = ∑ i, (f i).app x (v i) := by
  obtain rfl : d = Fintype.ofFinite ι := Subsingleton.elim ..
  let := Fintype.ofFinite ι
  change (∑ i, ((f i).appL x).comp (LinearMap.proj i)) v = _
  rw [LinearMap.sum_apply]
  rfl

@[simp] lemma qsumHom_app (f : ∀ i, M i ⟶ N i) (v) (i) :
    (qsumHom f).app x v i = (f i).app x (v i) := rfl

@[simp] lemma sumLift_proj (f : ∀ i, P ⟶ M i) (i) :
    sumLift f ≫ sumProj M i = f i := rfl

@[simp] lemma incl_sumDesc (f : ∀ i, M i ⟶ P) (i) :
    incl M i ≫ sumDesc f = f i := by
  classical
  let := Fintype.ofFinite ι
  ext
  simp [sumDesc_app, incl_app]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · simp

end OAI.NumberTheory.Langlands.AG.QC
