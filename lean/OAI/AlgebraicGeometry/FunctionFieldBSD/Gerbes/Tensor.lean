module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Operations
public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Tensor product and internal Hom
-/

@[expose] public section
noncomputable section
open CategoryTheory hiding Injective
open OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme
open scoped Kronecker
open Matrix Function

open scoped TensorProduct

section
variable {R S : Type*} [CommRing R] {i j k l : Type*}

def tVec (s : i → R) (t : j → R) : i × j → R :=
  fun p ↦ s p.1 * t p.2

variable (s s' : i → R) (t t' : j → R)

@[simp] lemma tVec_apply (p) : tVec s t p = s p.1 * t p.2 := rfl

@[simp] lemma zero_tVec : tVec (0 : i → R) t = 0 := funext fun _ ↦ zero_mul _

@[simp] lemma tVec_zero : tVec s (0 : j → R) = 0 := funext fun _ ↦ mul_zero _

lemma add_tVec : tVec (s+s') t = tVec s t + tVec s' t := funext fun _ ↦ add_mul ..

lemma tVec_add : tVec s (t+t') = tVec s t + tVec s t' := funext fun _ ↦ mul_add ..

lemma smul_tVec [SMul S R] [IsScalarTower S R R] (c : S) (s : i → R) (t : j → R) :
    tVec (c • s) t = c • tVec s t := funext fun _ ↦ smul_mul_assoc ..

lemma tVec_smul [SMul S R] [SMulCommClass S R R] (c : S) (s : i → R) (t : j → R) :
    tVec s (c • t) = c • tVec s t := funext fun _ ↦ mul_smul_comm ..

lemma comp_tVec [CommRing S] (f : R →+* S) : f ∘ tVec s t = tVec (f ∘ s) (f ∘ t) :=
  funext fun _ ↦ map_mul f _ _

lemma tVec_eq_vec : tVec s t = (vecMulVec t s).vec :=
  funext fun _ ↦ mul_comm _ _

lemma kronecker_mulVec_tVec [Fintype i] [Fintype j]
    (F : Matrix k i R) (G : Matrix l j R) :
    (F ⊗ₖ G) *ᵥ tVec s t = tVec (F *ᵥ s) (G *ᵥ t) := by
  rw [tVec_eq_vec,kronecker_mulVec_vec,mul_vecMulVec,vecMulVec_mul,vecMul_transpose,tVec_eq_vec]

def tVecBilin (S : Type*) [CommRing S] [Algebra S R] :
    (i → R) →ₗ[S] (j → R) →ₗ[S] (i × j → R) :=
  LinearMap.mk₂ S tVec add_tVec smul_tVec tVec_add tVec_smul

@[simp] lemma tVecBilin_apply [CommRing S] [Algebra S R] : tVecBilin S s t = tVec s t := rfl

section
variable [Fintype i] [DecidableEq i]

def tVecEquiv (R : Type*) [CommRing R] :
    (i → R) ⊗[R] (j → R) ≃ₗ[R] (i × j → R) :=
  TensorProduct.comm R _ _ ≪≫ₗ TensorProduct.piScalarRight R R (j → R) i ≪≫ₗ
  (LinearEquiv.curry R R i j).symm

@[simp] lemma tVecEquiv_tmul : tVecEquiv R (s ⊗ₜ t) = tVec s t := by
  funext ⟨a,b⟩
  simp [tVecEquiv]

end

@[elab_as_elim]
lemma tVec_induction [Fintype i] {motive : (i × j → R) → Prop} (x)
    (tVec : ∀ s t, motive (tVec s t))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x := by
  classical
  obtain ⟨x,rfl⟩ := (tVecEquiv R).surjective x
  induction x with
  | tmul s t => simpa using tVec s t
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

lemma _root_.Matrix.rmap_kronecker [CommRing S]
    (f : R →+* S) (A : Matrix i j R) (B : Matrix k l R) :
    (A ⊗ₖ B).map f = (A.map f) ⊗ₖ (B.map f) :=
  Matrix.ext fun _ _ ↦ map_mul f _ _

variable [Fintype i] [Fintype j] [Fintype k] [Fintype l]

lemma _root_.Matrix.IsEquiv.kronecker {A : Matrix i j R} {B : Matrix k l R}
    (h : A.IsEquiv) (g : B.IsEquiv) : (A ⊗ₖ B).IsEquiv := by
  classical
  obtain ⟨C,a,b⟩ := h.exists_inv
  obtain ⟨D,c,d⟩ := g.exists_inv
  exact .of_inverse (C ⊗ₖ D)
    (by rw [← mul_kronecker_mul,a,c,one_kronecker_one])
    (by rw [← mul_kronecker_mul,b,d,one_kronecker_one])

omit [Fintype i] [Fintype k] in
lemma kronecker_mulVec_inj {A : Matrix i j R} {B : Matrix k l R}
    (hA : Injective A.mulVec) (hB : Injective B.mulVec) : Injective (A ⊗ₖ B).mulVec := by
  intro x y e
  obtain ⟨x,rfl⟩ := vec_bijective.surjective x
  obtain ⟨y,rfl⟩ := vec_bijective.surjective y
  rw [kronecker_mulVec_vec,kronecker_mulVec_vec,vec_inj,Matrix.mul_assoc,Matrix.mul_assoc] at e
  have d := congrArg Matrix.transpose (mul_left_cancel_of_injective hB e)
  rw [transpose_mul,transpose_mul,transpose_transpose] at d
  rw [transpose_injective (mul_left_cancel_of_injective hA d)]

lemma kronecker_mulVec_surj {A : Matrix i j R} {B : Matrix k l R}
    (hA : Function.Surjective A.mulVec) (hB : Function.Surjective B.mulVec) :
    Function.Surjective (A ⊗ₖ B).mulVec := by
  classical
  obtain ⟨C,a⟩ := mulVec_surj_iff.mp hA
  obtain ⟨D,b⟩ := mulVec_surj_iff.mp hB
  exact mulVec_surj_iff.mpr ⟨C ⊗ₖ D, by rw [← mul_kronecker_mul,a,b,one_kronecker_one]⟩

end

namespace TB

variable {X Y Z : Scheme.{0}}
variable {i j k : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
  [Fintype k] [DecidableEq k]
variable {l : Type} [Fintype l] [DecidableEq l]
variable (A : X.TB i) (B : X.TB j) (C : X.TB k) (D : X.TB l)

def tensor : X.TB (i × j) :=
  ⟨A.mat ⊗ₖ B.mat, A.equiv.kronecker B.equiv⟩

@[simp] lemma mat_tensor : (A.tensor B).mat = A.mat ⊗ₖ B.mat := rfl

@[simp] lemma tensor_one_one : (1 : X.TB i).tensor (1 : X.TB j) = 1 :=
  ext one_kronecker_one

@[simp] lemma pull_tensor (f : Y ⟶ X) : (A.tensor B).pull f = (A.pull f).tensor (B.pull f) :=
  ext (rmap_kronecker ..)

lemma tensor_tw_left (L) : (A.tw L).tensor B = (A.tensor B).tw L :=
  ext (smul_kronecker ..)

lemma tensor_tw_right (L) : A.tensor (B.tw L) = (A.tensor B).tw L :=
  ext (kronecker_smul ..)

lemma tensor_tw (L M) : (A.tw L).tensor (B.tw M) = (A.tensor B).tw (L*M) := by
  rw [tensor_tw_right,tensor_tw_left,tw_tw]

lemma tensor_twist (L M) :
    (A.twist L).tensor (B.twist M) = (A.tensor B).twist (L*M) := by simp [tensor_tw]

@[simp] lemma dual_tensor : (A.tensor B).dual = A.dual.tensor B.dual := by
  have q : (A.mat ⊗ₖ B.mat)⁻¹ = A.mat⁻¹ ⊗ₖ B.mat⁻¹ :=
    inv_eq_left_inv (by rw [← mul_kronecker_mul,A.equiv.inv_mul,B.equiv.inv_mul,one_kronecker_one])
  exact ext (by rw [mat_dual,mat_tensor,q]; rfl)

lemma det_tensor :
    (A.tensor B).det = A.det ^ Fintype.card j * B.det ^ Fintype.card i :=
  TL.ext (by simp [det_kronecker])

lemma tensor_reindex (e : i ≃ k) (f : j ≃ l) :
    (A.reindex e).tensor (B.reindex f) = (A.tensor B).reindex (e.prodCongr f) := rfl

lemma reindex_tensor_comm :
    (A.tensor B).reindex (Equiv.prodComm ..) = B.tensor A :=
  ext (Matrix.ext fun _ _ ↦ mul_comm ..)

lemma reindex_tensor_assoc :
    ((A.tensor B).tensor C).reindex (Equiv.prodAssoc ..) = A.tensor (B.tensor C) :=
  ext (Matrix.ext fun _ _ ↦ mul_assoc ..)

lemma reindex_tensor_one [Unique j] :
    (A.tensor (1 : X.TB j)).reindex (Equiv.prodUnique ..) = A := by
  refine ext (Matrix.ext fun a b ↦ ?_)
  change A.mat a b * (1 : Matrix j j X.R1) default default = _
  rw [one_apply_eq,mul_one]

lemma reindex_one_tensor [Unique j] :
    ((1 : X.TB j).tensor A).reindex (Equiv.uniqueProd ..) = A := by
  refine ext (Matrix.ext fun a b ↦ ?_)
  change (1 : Matrix j j X.R1) default default * A.mat a b = _
  rw [one_apply_eq,one_mul]

lemma reindex_tensor_bundle (L : X.TL) :
    (A.tensor L.bundle).reindex (Equiv.prodUnique ..) = A.tw L := by
  rw [TL.bundle,tensor_tw_right,reindex_tw,reindex_tensor_one]

lemma reindex_bundle_tensor (L : X.TL) :
    (L.bundle.tensor A).reindex (Equiv.uniqueProd ..) = A.tw L := by
  rw [TL.bundle,tensor_tw_left,reindex_tw,reindex_one_tensor]

lemma tensor_comm : (A.tensor B).Isomorphic (B.tensor A) :=
  isomorphic_of_reindex _ (reindex_tensor_comm ..)

lemma tensor_assoc : ((A.tensor B).tensor C).Isomorphic (A.tensor (B.tensor C)) :=
  isomorphic_of_reindex _ (reindex_tensor_assoc ..)

lemma tensor_one [Unique j] : (A.tensor (1 : X.TB j)).Isomorphic A :=
  isomorphic_of_reindex _ (reindex_tensor_one ..)

lemma one_tensor [Unique j] : ((1 : X.TB j).tensor A).Isomorphic A :=
  isomorphic_of_reindex _ (reindex_one_tensor ..)

lemma tensor_bundle (L : X.TL) : (A.tensor L.bundle).Isomorphic (A.tw L) :=
  isomorphic_of_reindex _ (reindex_tensor_bundle ..)

lemma bundle_tensor (L : X.TL) : (L.bundle.tensor A).Isomorphic (A.tw L) :=
  isomorphic_of_reindex _ (reindex_bundle_tensor ..)

variable {A B C D} {g h : X.Gerb}

lemma Charge.tensor (hA : A.Charge g) (hB : B.Charge h) :
    (A.tensor B).Charge (g*h) := by
  rw [Charge,mat_tensor,rmap_kronecker,rmap_kronecker,rmap_kronecker,hA.eq,hB.eq,
    smul_kronecker,kronecker_smul,smul_smul,map_mul,mul_kronecker_mul]

lemma Neutral.tensor (hA : A.Neutral) (hB : B.Neutral) : (A.tensor B).Neutral := by
  simpa using Charge.tensor hA hB

lemma Reg.tensor {s t} (hs : A.Reg s) (ht : B.Reg t) :
    (A.tensor B).Reg (tVec s t) := by
  rw [Reg,mat_tensor,comp_tVec,comp_tVec,kronecker_mulVec_tVec,hs.eq,ht.eq]

lemma Hom.tensor {F G} (hF : A.Hom C F) (hG : B.Hom D G) :
    (A.tensor B).Hom (C.tensor D) (F ⊗ₖ G) := by
  rw [Hom,mat_tensor,mat_tensor,rmap_kronecker,rmap_kronecker,
    ← mul_kronecker_mul,hF.eq,hG.eq,mul_kronecker_mul]

lemma Iso.tensor {F G} (hF : A.Iso C F) (hG : B.Iso D G) :
    (A.tensor B).Iso (C.tensor D) (F ⊗ₖ G) :=
  ⟨hF.hom.tensor hG.hom,hF.equiv.kronecker hG.equiv⟩

lemma Frame.tensor {F G} (hF : A.Frame F) (hG : B.Frame G) :
    (A.tensor B).Frame (F ⊗ₖ G) := by
  simpa using Iso.tensor hF hG

lemma Isomorphic.tensor (hF : A.Isomorphic C) (hG : B.Isomorphic D) :
    (A.tensor B).Isomorphic (C.tensor D) :=
  let ⟨_,hF⟩ := hF; let ⟨_,hG⟩ := hG
  (hF.tensor hG).isomorphic

lemma tensor_gauge {F : Matrix k i X.R0} {G : Matrix l j X.R0}
    (hF : F.IsEquiv) (hG : G.IsEquiv) :
    (A.gauge hF).tensor (B.gauge hG) = (A.tensor B).gauge (hF.kronecker hG) :=
  ((A.iso_gauge hF).tensor (B.iso_gauge hG)).unique_target (iso_gauge _ _).hom

variable {R : Type} [CommRing R]

def secTensor (A : X.TB i) (B : X.TB j) (f : X ⟶ Sp R) :
    A.sec f →ₗ[R] B.sec f →ₗ[R] (A.tensor B).sec f := by
  letI := f.algR0
  exact LinearMap.mk₂ R (fun s t ↦ ⟨_,Reg.tensor s.property t.property⟩)
    (fun _ _ _ ↦ Subtype.ext (add_tVec ..))
    (fun _ _ _ ↦ Subtype.ext (smul_tVec ..))
    (fun _ _ _ ↦ Subtype.ext (tVec_add ..))
    (fun _ _ _ ↦ Subtype.ext (tVec_smul ..))

@[simp] lemma secTensor_apply (f : X ⟶ Sp R) (s : A.sec f) (t : B.sec f) :
    (A.secTensor B f s t).val = tVec s.val t.val := rfl

/-- The internal Hom bundle is just A.dual.tensor B. -/
lemma reg_dual_tensor {F : Matrix j i X.R0} :
    (A.dual.tensor B).Reg F.vec ↔ A.Hom B F := by
  rw [Reg,mat_tensor,mat_dual,← vec_map,← vec_map,kronecker_mulVec_vec,transpose_transpose,
    vec_inj,Hom]
  constructor
  · intro h
    rw [h,Matrix.mul_assoc,A.equiv.inv_mul,Matrix.mul_one]
  · intro h
    rw [← h,Matrix.mul_assoc,A.equiv.mul_inv,Matrix.mul_one]

lemma Hom.vec {F} (h : A.Hom B F) : (A.dual.tensor B).Reg F.vec := reg_dual_tensor.mpr h

lemma Charge.neutral_dual_tensor (hA : A.Charge g) (hB : B.Charge g) :
    (A.dual.tensor B).Neutral := by
  simpa using hA.dual.tensor hB

def homSpaceEquiv (A : X.TB i) (B : X.TB j) (f : X ⟶ Sp R) :
    A.homSpace B f ≃ₗ[R] (A.dual.tensor B).sec f :=
  LinearEquiv.ofBijective
    { toFun := fun F ↦ ⟨F.val.vec,Hom.vec F.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (by
      refine ⟨fun F G h ↦ Subtype.ext (vec_inj.mp (congrArg Subtype.val h)), ?_⟩
      rintro ⟨x,hx⟩
      obtain ⟨F,rfl⟩ := vec_bijective.surjective x
      exact ⟨⟨F,reg_dual_tensor.mp hx⟩,rfl⟩)

@[simp] lemma homSpaceEquiv_apply (f : X ⟶ Sp R) (F : A.homSpace B f) :
    (A.homSpaceEquiv B f F).val = F.val.vec := rfl

lemma hom_tensor_left {F : Matrix k (i × j) X.R0} :
    (A.tensor B).Hom C F ↔
    A.Hom (B.dual.tensor C) (.of fun p a ↦ F p.2 (a,p.1)) := by
  rw [← reg_dual_tensor,← reg_dual_tensor,dual_tensor,← reindex_tensor_assoc,reg_reindex]
  rfl

end TB

section
variable (R : Type*) [CommRing R] {i j : Type*} [DecidableEq i] [DecidableEq j]

def evalMat : Matrix j ((i × j) × i) R :=
  .of fun b p ↦ (1 : Matrix (i × j) (i × j) R) (p.2,b) p.1

variable {R}

lemma map_evalMat {S : Type*} [CommRing S] (f : R →+* S) :
    (evalMat (i := i) (j := j) R).map f = evalMat S :=
  Matrix.ext fun b p ↦ congrArg (fun M : Matrix (i × j) (i × j) S ↦ M (p.2,b) p.1) (rmap_one f)

lemma evalMat_mulVec [Fintype i] [Fintype j] (F : Matrix j i R) (s : i → R) :
    evalMat R *ᵥ tVec F.vec s = F *ᵥ s := by
  funext b
  rw [mulVec_apply_eq_sum,mulVec_apply_eq_sum,Fintype.sum_prod_type_right]
  simp [evalMat,one_apply]

end

namespace TB
variable {X Y Z : Scheme.{0}}
variable {i j k : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
  [Fintype k] [DecidableEq k]
lemma hom_eval (A : X.TB i) (B : X.TB j) :
    ((A.dual.tensor B).tensor A).Hom B (evalMat X.R0) := by
  rw [hom_tensor_left]
  exact hom_id _

end TB

end AlgebraicGeometry.Scheme
