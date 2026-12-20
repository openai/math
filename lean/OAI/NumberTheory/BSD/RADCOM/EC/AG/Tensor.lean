module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Exact
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Biprod
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Vec

/-! # Tensor and internal Hom -/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}

open Space

variable {m n p q : Type}

open scoped Matrix Kronecker

namespace Mat

variable {R S : Type*}

/-- Column-vectorization. -/
def vec (f : Matrix n m R) : Matrix (m × n) Unit R := .of fun i _ => f i.2 i.1

def unvec (v : Matrix (m × n) Unit R) : Matrix n m R := .of fun i j => v (j,i) ()

@[simp] lemma unvec_vec (f : Matrix n m R) : unvec (vec f) = f := rfl
@[simp] lemma vec_unvec (v : Matrix (m × n) Unit R) : vec (unvec v) = v := rfl

lemma vec_injective : Function.Injective (vec : Matrix n m R → _) :=
  fun _ _ h => congrArg unvec h

lemma vec_map (f : Matrix n m R) (φ : R → S) : (vec f).map φ = vec (f.map φ) := rfl

lemma vec_smul [SMul S R] (r : S) (f : Matrix n m R) : vec (r • f) = r • vec f := rfl

variable [CommRing R] [CommRing S]

lemma kron_map {F : Type*} [FunLike F R S] [RingHomClass F R S] (φ : F)
    (a : Matrix m n R) (b : Matrix p q R) :
    (a ⊗ₖ b).map φ = a.map φ ⊗ₖ b.map φ :=
  Matrix.ext fun _ _ => map_mul φ _ _

lemma kron_transpose (a : Matrix m n R) (b : Matrix p q R) :
    (a ⊗ₖ b)ᵀ = aᵀ ⊗ₖ bᵀ := rfl

lemma kron_mul_vec [Fintype m] [Fintype n]
    (a : Matrix p m R) (b : Matrix q n R) (f : Matrix n m R) :
    (a ⊗ₖ b) * vec f = vec (b * f * aᵀ) :=
  Matrix.ext fun i _ => congrFun (Matrix.kronecker_mulVec_vec b f a) i

lemma vec_mul_mul [Fintype m] [Fintype n]
    (b : Matrix q n R) (f : Matrix n m R) (a : Matrix m p R) :
    vec (b * f * a) = (aᵀ ⊗ₖ b) * vec f := (kron_mul_vec ..).symm

lemma vec_left [Fintype m] [DecidableEq m] [Fintype n]
    (b : Matrix q n R) (f : Matrix n m R) :
    vec (b * f) = ((1 : Matrix m m R) ⊗ₖ b) * vec f := by
  rw [kron_mul_vec, Matrix.transpose_one, Matrix.mul_one]

lemma vec_right [Fintype m] [Fintype n] [DecidableEq n]
    (f : Matrix n m R) (a : Matrix m p R) :
    vec (f * a) = (aᵀ ⊗ₖ (1 : Matrix n n R)) * vec f := by
  rw [kron_mul_vec, Matrix.transpose_transpose, Matrix.one_mul]

lemma SplitMono.kron [Fintype m] [DecidableEq n] [Fintype p] [DecidableEq q]
    {a : Matrix m n R} {b : Matrix p q R} (ha : SplitMono a) (hb : SplitMono b) :
    SplitMono (a ⊗ₖ b) := by
  obtain ⟨c,e⟩ := ha; obtain ⟨d,h⟩ := hb
  exact ⟨c ⊗ₖ d, by rw [← Matrix.mul_kronecker_mul, e, h, Matrix.one_kronecker_one]⟩

lemma SplitEpi.kron [DecidableEq m] [Fintype n] [DecidableEq p] [Fintype q]
    {a : Matrix m n R} {b : Matrix p q R} (ha : SplitEpi a) (hb : SplitEpi b) :
    SplitEpi (a ⊗ₖ b) := by
  obtain ⟨c,e⟩ := ha; obtain ⟨d,h⟩ := hb
  exact ⟨c ⊗ₖ d, by rw [← Matrix.mul_kronecker_mul, e, h, Matrix.one_kronecker_one]⟩

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

lemma kron_unit {a : Matrix m m R} {b : Matrix n n R}
    (ha : IsUnit a) (hb : IsUnit b) : IsUnit (a ⊗ₖ b) :=
  ((SplitMono.of_unit ha).kron (SplitMono.of_unit hb)).unit

lemma kron_inv {a : Matrix m m R} {b : Matrix n n R}
    (ha : IsUnit a) (hb : IsUnit b) : (a ⊗ₖ b)⁻¹ = a⁻¹ ⊗ₖ b⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.mul_kronecker_mul, inv_mul ha, inv_mul hb, Matrix.one_kronecker_one]

variable {f : Matrix n m R} {g : Matrix p n R}

lemma Split.kron_one (h : Split f g) :
    Split (f ⊗ₖ (1 : Matrix q q R)) (g ⊗ₖ (1 : Matrix q q R)) := by
  refine split_iff.mpr ⟨?_, h.mono.kron (.of_unit isUnit_one), h.epi.kron (.of_unit isUnit_one),
    fun _ => by simp only [Fintype.card_prod, h.card, add_mul]⟩
  rw [← Matrix.mul_kronecker_mul, h.zero, Matrix.zero_kronecker]

lemma Split.one_kron (h : Split f g) :
    Split ((1 : Matrix q q R) ⊗ₖ f) ((1 : Matrix q q R) ⊗ₖ g) := by
  refine split_iff.mpr ⟨?_, (SplitMono.of_unit isUnit_one).kron h.mono,
    (SplitEpi.of_unit isUnit_one).kron h.epi, fun _ => by
      simp only [Fintype.card_prod, h.card, mul_add]⟩
  rw [← Matrix.mul_kronecker_mul, h.zero, Matrix.kronecker_zero]

end Mat

lemma Grid.mat_kron {ι : Type} {R : ι → LR A} {S : LR A} (g : Grid R S)
    (a : ∀ i, Matrix m n (R i)) (b : ∀ i, Matrix p q (R i)) :
    g.mat (fun i => a i ⊗ₖ b i) = g.mat a ⊗ₖ g.mat b :=
  Matrix.ext fun i j => map_mul g (fun k => a k i.1 j.1) (fun k => b k i.2 j.2)

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

namespace Bundle

variable (V : Bundle X m) (W : Bundle X n)

def tensor : Bundle X (m × n) :=
  mkFast (fun t => V.act t ⊗ₖ W.act t)
    (fun t => Mat.kron_unit (V.unit t) (W.unit t))
    (fun _ _ _ => by dsimp only; rw [V.proj, W.proj, Matrix.one_kronecker_one])
    (fun _ _ _ => by dsimp only; rw [V.comp, W.comp, Matrix.mul_kronecker_mul, Grid.mat_kron])

lemma tensor_act {S} (t : X.Test S) :
    (V.tensor W).act t = V.act t ⊗ₖ W.act t := rfl

lemma tensor_free : (free X m).tensor (free X n) = free X (m × n) :=
  ext fun _ => Matrix.one_kronecker_one

lemma pull_tensor (u : Y ⟶ X) : (V.tensor W).pull u = (V.pull u).tensor (W.pull u) := rfl

lemma base_tensor (φ : A →+* B) : (V.tensor W).base φ = (V.base φ).tensor (W.base φ) := rfl

lemma twist_tensor (L : Line X) : (V.twist L).tensor W = (V.tensor W).twist L :=
  ext fun _ => Matrix.smul_kronecker ..

lemma tensor_twist (L : Line X) : V.tensor (W.twist L) = (V.tensor W).twist L :=
  ext fun _ => Matrix.kronecker_smul ..

lemma dual_tensor : (V.tensor W).dual = V.dual.tensor W.dual := by
  apply ext
  intro S t
  rw [dual_act, tensor_act, Mat.kron_inv (V.unit t) (W.unit t)]
  rfl

lemma tensor_comm :
    (V.tensor W).reindex (Equiv.prodComm m n) = W.tensor V :=
  ext fun _ => Matrix.ext fun _ _ => mul_comm _ _

lemma tensor_assoc (P : Bundle X p) :
    ((V.tensor W).tensor P).reindex (Equiv.prodAssoc m n p) = V.tensor (W.tensor P) :=
  ext fun _ => Matrix.ext fun _ _ => mul_assoc _ _ _

lemma tensor_bundle_left (L : Line X) :
    (L.bundle.tensor V).reindex (Equiv.punitProd m) = V.twist L := rfl

lemma tensor_bundle_right (L : Line X) :
    (V.tensor L.bundle).reindex (Equiv.prodPUnit m) = V.twist L :=
  ext fun _ => Matrix.ext fun _ _ => mul_comm _ _

section

variable {V W} {P : Bundle X p} {Q : Bundle X q}

lemma kron_mem {a : Matrix p m X.Fn} {b : Matrix q n X.Fn}
    (ha : a ∈ V.hom P) (hb : b ∈ W.hom Q) :
    a ⊗ₖ b ∈ (V.tensor W).hom (P.tensor Q) := by
  intro S t
  rw [Mat.kron_map, Mat.kron_map, tensor_act, tensor_act, ← Matrix.mul_kronecker_mul,
    ha t, hb t, Matrix.mul_kronecker_mul]

lemma Frame.tensor {a : Matrix m m X.Fn} {b : Matrix n n X.Fn}
    (ha : V.Frame a) (hb : W.Frame b) : (V.tensor W).Frame (a ⊗ₖ b) where
  mem := by simpa only [tensor_free] using kron_mem ha.mem hb.mem
  unit := Mat.kron_unit ha.unit hb.unit

end

abbrev ihom : Bundle X (m × n) := V.dual.tensor W

lemma vec_mem (f : Matrix n m X.Fn) : Mat.vec f ∈ (V.ihom W).sects ↔ f ∈ V.hom W := by
  rw [mem_sects, mem_hom]
  refine forall_congr' fun S => forall_congr' fun t => ?_
  rw [Mat.vec_map, Mat.vec_map, ihom, tensor_act, dual_act, Mat.kron_mul_vec,
    Matrix.transpose_transpose, Mat.vec_injective.eq_iff]
  constructor
  · intro h; rw [h, Matrix.mul_assoc, Mat.inv_mul (V.unit t), Matrix.mul_one]
  · intro h; rw [← h, Matrix.mul_assoc, Mat.mul_inv (V.unit t), Matrix.mul_one]

def vecEquivReg : V.hom W ≃ₗ[X.Reg] (V.ihom W).sects where
  toFun f := ⟨_, (vec_mem V W _).mpr f.property⟩
  invFun v := ⟨Mat.unvec v.val, (vec_mem V W _).mp v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def vecEquiv : V.hom W ≃ₗ[A] (V.ihom W).sects :=
  (vecEquivReg V W).restrictScalars A

lemma pull_ihom (u : Y ⟶ X) : (V.ihom W).pull u = (V.pull u).ihom (W.pull u) := rfl

lemma base_ihom (φ : A →+* B) : (V.ihom W).base φ = (V.base φ).ihom (W.base φ) := rfl

lemma ihom_twist (L : Line X) : V.ihom (W.twist L) = (V.ihom W).twist L := tensor_twist ..

lemma twist_ihom (L : Line X) : (V.twist L).ihom W = (V.ihom W).twist (-L) := by
  rw [ihom, ihom, dual_twist, twist_tensor]

@[simp] lemma vecEquiv_val (f : V.hom W) : (vecEquiv V W f).val = Mat.vec f.val := rfl

@[simp] lemma vecEquiv_symm_val (v : (V.ihom W).sects) :
    ((vecEquiv V W).symm v).val = Mat.unvec v.val := rfl

end Bundle

namespace Mat

section
variable {i j : Type} {R S : Type*} [CommRing R]

def tmul (s : Matrix i Unit R) (t : Matrix j Unit R) : Matrix (i × j) Unit R :=
  .of fun a u => s a.1 u * t a.2 u

@[simp] lemma tmul_apply (s : Matrix i Unit R) (t : Matrix j Unit R) (a u) :
    tmul s t a u = s a.1 u * t a.2 u := rfl

lemma tmul_map [CommRing S] {F : Type*} [FunLike F R S] [RingHomClass F R S] (φ : F)
    (s : Matrix i Unit R) (t : Matrix j Unit R) :
    (tmul s t).map φ = tmul (s.map φ) (t.map φ) :=
  Matrix.ext fun _ _ => map_mul φ _ _

lemma tmul_vec (s : Matrix i Unit R) (t : Matrix j Unit R) :
    tmul s t = vec (t * sᵀ) := by
  ext; simp [vec, Matrix.mul_apply, mul_comm]

lemma kron_mul_tmul {k l : Type} [Fintype i] [Fintype j]
    (a : Matrix k i R) (b : Matrix l j R) (s : Matrix i Unit R) (t : Matrix j Unit R) :
    (a ⊗ₖ b) * tmul s t = tmul (a*s) (b*t) := by
  simp only [tmul_vec, kron_mul_vec, Matrix.transpose_mul, Matrix.mul_assoc]

end

end Mat

namespace Bundle

variable {V : Bundle X m} {W : Bundle X n}

lemma tmul_mem {s : Matrix m Unit X.Fn} {t : Matrix n Unit X.Fn}
    (hs : s ∈ V.sects) (ht : t ∈ W.sects) : Mat.tmul s t ∈ (V.tensor W).sects := by
  rw [mem_sects]
  intro S u
  rw [Mat.tmul_map, Mat.tmul_map, tensor_act, Mat.kron_mul_tmul,
    mem_sects.mp hs u, mem_sects.mp ht u]

variable (V W)

def Γtensor : V.sects →ₗ[A] W.sects →ₗ[A] (V.tensor W).sects :=
  LinearMap.mk₂ A (fun s t => ⟨_,tmul_mem s.property t.property⟩)
    (fun _ _ _ => Subtype.ext (Matrix.ext fun _ _ => add_mul ..))
    (fun a s t => Subtype.ext (Matrix.ext fun i u => smul_mul_assoc a (s.val i.1 u) (t.val i.2 u)))
    (fun _ _ _ => Subtype.ext (Matrix.ext fun _ _ => mul_add ..))
    (fun a s t => Subtype.ext (Matrix.ext fun i u => mul_smul_comm a (s.val i.1 u) (t.val i.2 u)))

@[simp] lemma Γtensor_val (s : V.sects) (t : W.sects) :
    (Γtensor V W s t).val = Mat.tmul s.val t.val := rfl

end Bundle

end OAI.NumberTheory.BSD.RADCOM.AG
