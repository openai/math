module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Tensor
public import OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker

/-!
# Finite tensor products

API uses `piKronecker` and `piKVec` from seed; open `OAI.NumberTheory.Transcendence.MatrixApprox`.
-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme
open Matrix Function MatrixApprox

namespace TB
variable {X Y : Scheme.{0}}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {i j : ι → Type} [∀ a, Fintype (i a)] [∀ a, DecidableEq (i a)]
  [∀ a, Fintype (j a)] [∀ a, DecidableEq (j a)]
variable (A : ∀ a, X.TB (i a)) (B : ∀ a, X.TB (j a))

def tprod : X.TB (∀ a, i a) :=
  ⟨piKronecker (fun a ↦ (A a).mat),
   (isUnit_piKronecker (fun a ↦ (A a).equiv.isUnit)).mat_isEquiv⟩

@[simp] lemma mat_tprod : (tprod A).mat = piKronecker (fun a ↦ (A a).mat) := rfl

@[simp] lemma pull_tprod (f : Y ⟶ X) :
    (tprod A).pull f = tprod (fun a ↦ (A a).pull f) :=
  ext (piKronecker_map ..).symm

@[simp] lemma tprod_one : tprod (fun a ↦ (1 : X.TB (i a))) = 1 :=
  ext piKronecker_one

lemma tprod_tw (L : ι → X.TL) :
    tprod (fun a ↦ (A a).tw (L a)) = (tprod A).tw (∏ a, L a) := by
  apply ext
  simp only [mat_tprod,mat_tw,map_prod]
  exact piKronecker_smul ..

lemma tprod_twist (L : ι → X.Line) :
    tprod (fun a ↦ (A a).twist (L a)) = (tprod A).twist (∏ a, L a) := by
  simp [tprod_tw]

@[simp] lemma dual_tprod : (tprod A).dual = tprod (fun a ↦ (A a).dual) := by
  apply ext
  simp only [mat_dual,mat_tprod]
  rw [piKronecker_transpose,piKronecker_inv (fun a ↦ (A a).equiv.isUnit)]

lemma tprod_reindex (e : ∀ a, i a ≃ j a) :
    tprod (fun a ↦ (A a).reindex (e a)) = (tprod A).reindex (Equiv.piCongrRight e) := rfl

lemma tprod_empty [IsEmpty ι] : tprod A = 1 := by
  rw [show A = fun _ ↦ 1 from funext fun a ↦ isEmptyElim a,tprod_one]

lemma tprod_unique [Unique ι] :
    tprod A = (A default).reindex (Equiv.piUnique i).symm :=
  ext (piKronecker_unique ..)

lemma tprod_split (a : ι) :
    tprod A = ((A a).tensor (tprod fun b : {b // b ≠ a} ↦ A b)).reindex
      (Equiv.piSplitAt a i).symm :=
  ext (piKronecker_split _ a)

lemma tprod_iso_split (a : ι) :
    (tprod A).Isomorphic ((A a).tensor (tprod fun b : {b // b ≠ a} ↦ A b)) := by
  rw [tprod_split A a]; exact (isomorphic_reindex ..).symm

lemma tprod_subtype (p : ι → Prop) [DecidablePred p] :
    tprod A =
      ((tprod fun b : {b // p b} ↦ A b).tensor (tprod fun b : {b // ¬p b} ↦ A b)).reindex
      (Equiv.piEquivPiSubtypeProd p i).symm :=
  ext (piKronecker_subtype ..)

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma tprod_equiv (e : κ ≃ ι) :
    tprod (fun a ↦ A (e a)) = (tprod A).reindex (e.piCongrLeft i).symm :=
  ext (piKronecker_equiv (fun a ↦ (A a).mat) e)

lemma tprod_sum_type {k : ι ⊕ κ → Type} [∀ a, Fintype (k a)] [∀ a, DecidableEq (k a)]
    (C : ∀ a, X.TB (k a)) :
    tprod C = ((tprod fun a ↦ C (.inl a)).tensor (tprod fun b ↦ C (.inr b))).reindex
      (Equiv.sumPiEquivProdPi k).symm :=
  ext (piKronecker_sum_type _)

lemma tprod_tensor :
    tprod (fun a ↦ (A a).tensor (B a)) =
    ((tprod A).tensor (tprod B)).reindex (Equiv.arrowProdEquivProdArrow _ _ _).symm :=
  ext (Matrix.ext fun _ _ ↦ Finset.prod_mul_distrib)

variable {A B}

lemma charge_tprod {g : ι → X.Gerb} (h : ∀ a, (A a).Charge (g a)) :
    (tprod A).Charge (∏ a, g a) := by
  rw [Charge,mat_tprod,map_prod,← piKronecker_map,← piKronecker_map,← piKronecker_map]
  simp only [fun a ↦ (h a).eq]
  rw [piKronecker_smul,piKronecker_mul]

lemma neutral_tprod (h : ∀ a, (A a).Neutral) : (tprod A).Neutral := by
  simpa using charge_tprod h

lemma reg_tprod {s : ∀ a, i a → X.R0} (h : ∀ a, (A a).Reg (s a)) :
    (tprod A).Reg (piKVec s) := by
  rw [Reg,mat_tprod,← piKVec_map,← piKVec_map,piKronecker_mulVec]
  simp only [fun a ↦ (h a).eq]

variable {F : ∀ a, Matrix (j a) (i a) X.R0}

lemma hom_tprod (h : ∀ a, (A a).Hom (B a) (F a)) :
    (tprod A).Hom (tprod B) (piKronecker F) := by
  rw [Hom,mat_tprod,mat_tprod,← piKronecker_map,← piKronecker_map,
    ← piKronecker_mul,← piKronecker_mul]
  simp only [fun a ↦ (h a).eq]

lemma _root_.Matrix.isEquiv_piKronecker {R : Type*} [CommRing R]
    {F : ∀ a, Matrix (j a) (i a) R} (h : ∀ a, (F a).IsEquiv) :
    (piKronecker F).IsEquiv := by
  choose G h₁ h₂ using fun a ↦ (h a).exists_inv
  exact .of_inverse (piKronecker G)
    (by rw [← piKronecker_mul]; simp only [h₁]; exact piKronecker_one)
    (by rw [← piKronecker_mul]; simp only [h₂]; exact piKronecker_one)

lemma iso_tprod (h : ∀ a, (A a).Iso (B a) (F a)) :
    (tprod A).Iso (tprod B) (piKronecker F) :=
  ⟨hom_tprod (fun a ↦ (h a).hom),isEquiv_piKronecker (fun a ↦ (h a).equiv)⟩

lemma isomorphic_tprod (h : ∀ a, (A a).Isomorphic (B a)) :
    (tprod A).Isomorphic (tprod B) := by
  choose F hF using h
  exact (iso_tprod hF).isomorphic

lemma frame_tprod {G : ∀ a, Matrix (i a) (i a) X.R0} (h : ∀ a, (A a).Frame (G a)) :
    (tprod A).Frame (piKronecker G) := by
  simpa using iso_tprod h

lemma tprod_gauge (h : ∀ a, (F a).IsEquiv) :
    tprod (fun a ↦ (A a).gauge (h a)) =
    (tprod A).gauge (isEquiv_piKronecker h) :=
  (iso_tprod fun a ↦ (A a).iso_gauge (h a)).unique_target (iso_gauge _ _).hom

variable {R : Type} [CommRing R]

def secTprod (A : ∀ a, X.TB (i a)) (f : X ⟶ Sp R) :
    MultilinearMap R (fun a ↦ (A a).sec f) ((tprod A).sec f) := by
  letI := f.algR0
  exact ((piKVecMulti.restrictScalars R).compLinearMap (fun a ↦ ((A a).sec f).subtype)).codRestrict _
    (fun v ↦ reg_tprod (fun a ↦ (v a).property))

@[simp] lemma secTprod_apply (f : X ⟶ Sp R) (v : ∀ a, (A a).sec f) :
    (secTprod A f v).val = piKVec (fun a ↦ (v a).val) := rfl

end TB
end AlgebraicGeometry.Scheme
