module
public import OAI.NumberTheory.BSD.AG.VB.Basic
public import OAI.NumberTheory.BSD.AG.Nary.Matrix
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Finite tensor products of vector bundles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG

open Filter Topology
open scoped Matrix

variable {X Y : Space} {I : Type}

theorem regAt_prod_aux {p : Point X} {v : I → Val X}
    (h : ∀ i, RegAt p (v i)) (s : Finset I) : RegAt p (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact RegAt.one
  | insert i s hi ih => rw [Finset.prod_insert hi]; exact (h i).mul ih

theorem MatReg.tensor_mat [Fintype I] {a b : I → Type} {p : Point X}
    {M : ∀ i, Matrix (b i) (a i) (Val X)} (h : ∀ i, MatReg p (M i)) :
    MatReg p (Tensor.mat M) :=
  fun _ _ => regAt_prod_aux (fun i => h i _ _) _

namespace VB

section
variable [Fintype I] [DecidableEq I]

def prodTensorFrame (E : I → VB X) (p : Point X) :
    (Matrix (∀ i, (E i).ι) (∀ i, (E i).ι) (Val X))ˣ :=
  assembleUnit fun q =>
    Tensor.unit fun i =>
      Units.map (Val.eval q.x).mapMatrix.toMonoidHom ((E i).frame p)

theorem prodTensorFrame_eq (E : I → VB X) (p : Point X) :
    prodTensorFrame E p = Tensor.unit (fun i => (E i).frame p) :=
  Units.ext (mat_ext fun q =>
    (Tensor.map_mat (Val.eval q.x) (fun i => ((E i).frame p).val)).symm)

theorem prodTensorFrame_coherence (E : I → VB X) (p : Point X) : ∀ᶠ q in 𝓝 p,
    MatReg q (((prodTensorFrame E q)⁻¹).val * (prodTensorFrame E p).val) ∧
    MatReg q (((prodTensorFrame E p)⁻¹).val * (prodTensorFrame E q).val) := by
  filter_upwards [eventually_all.mpr fun i => (E i).coherence p] with q h
  rw [prodTensorFrame_eq, prodTensorFrame_eq]
  constructor
  · have := MatReg.tensor_mat (fun i => (h i).1)
    rw [Tensor.mat_mul] at this
    exact this
  · have := MatReg.tensor_mat (fun i => (h i).2)
    rw [Tensor.mat_mul] at this
    exact this

end

/-- Finite tensor product of vector bundles. Strict for pullback. -/
@[implicit_reducible] def prodTensor [Finite I] (E : I → VB X) : VB X :=
  letI := Fintype.ofFinite I
  letI := Classical.typeDecidableEq I
  { ι := ∀ i, (E i).ι
    frame := prodTensorFrame E
    coherence := prodTensorFrame_coherence E }

theorem prodTensor_pull [Finite I] (E : I → VB X) (f : AG.Hom Y X) :
    (prodTensor E).pull f = prodTensor (fun i => (E i).pull f) := rfl

theorem prodTensor_frame [fin : Fintype I] (E : I → VB X) (p : Point X) :
    ((prodTensor E).frame p).val = Tensor.mat (fun i => ((E i).frame p).val) := by
  let := Classical.typeDecidableEq I
  let := Fintype.ofFinite I
  rw [Subsingleton.elim fin (Fintype.ofFinite I)]
  exact congrArg Units.val (prodTensorFrame_eq E p)

theorem prodTensor_inv_frame [fin : Fintype I] (E : I → VB X) (p : Point X) :
    (((prodTensor E).frame p)⁻¹).val = Tensor.mat (fun i => (((E i).frame p)⁻¹).val) := by
  let := Classical.typeDecidableEq I
  let := Fintype.ofFinite I
  rw [Subsingleton.elim fin (Fintype.ofFinite I)]
  exact congrArg (fun u => (u⁻¹).val) (prodTensorFrame_eq E p)

theorem rank_prodTensor [Fintype I] (E : I → VB X) :
    (prodTensor E).rank = ∏ i, (E i).rank := by
  classical
  unfold rank
  convert! Fintype.card_pi (α := fun i => (E i).ι)

variable {E F G : I → VB X}

theorem IsMatAt.prodTensor [fin : Fintype I] {p : Point X}
    {M : ∀ i, Matrix (F i).ι (E i).ι (Val X)}
    (h : ∀ i, IsMatAt (E i) (F i) p (M i)) :
    IsMatAt (VB.prodTensor E) (VB.prodTensor F) p (Tensor.mat M) := by
  rw [Subsingleton.elim fin (Fintype.ofFinite I)]
  let := Fintype.ofFinite I
  let := Classical.typeDecidableEq I
  rw [IsMatAt, prodTensor_inv_frame, prodTensor_frame]
  have := MatReg.tensor_mat h
  rw [Tensor.mat_mul, Tensor.mat_mul] at this
  exact this

def prodTensorRawLin [Finite I] (f : ∀ i, (E i).RawLin (F i)) :
    (prodTensor E).RawLin (prodTensor F) :=
  letI := Fintype.ofFinite I
  letI := Classical.typeDecidableEq I
  fun p => Tensor.lin (fun i => f i p)

theorem prodTensorRawLin_matrix [fin : Fintype I] (f : ∀ i, (E i).RawLin (F i)) :
    matrix (prodTensorRawLin f) = Tensor.mat (fun i => matrix (f i)) := by
  rw [Subsingleton.elim fin (Fintype.ofFinite I)]
  let := Fintype.ofFinite I
  let := Classical.typeDecidableEq I
  refine mat_ext fun p => ?_
  rw [matrix_eval, Tensor.map_mat]
  exact Tensor.lin_toMatrix (fun i => f i p)

namespace Hom

/-- Finite tensor product of morphisms on a space. Strict for pullback. -/
def prodTensor [Finite I] (f : ∀ i, E i ⟶ᵥ F i) : VB.prodTensor E ⟶ᵥ VB.prodTensor F where
  fiber := prodTensorRawLin fun i => (f i).fiber
  regular := by
    let := Fintype.ofFinite I
    rw [prodTensorRawLin_matrix]
    exact fun p => IsMatAt.prodTensor fun i => (f i).isMat p

theorem prodTensor_pull [Finite I] (f : ∀ i, E i ⟶ᵥ F i) (k : AG.Hom Y X) :
    (prodTensor f).pull k = prodTensor (fun i => (f i).pull k) := rfl

theorem prodTensor_mat [Fintype I] (f : ∀ i, E i ⟶ᵥ F i) :
    (prodTensor f).mat = Tensor.mat (fun i => (f i).mat) :=
  prodTensorRawLin_matrix _

theorem prodTensor_fiber [fin : Fintype I] [dec : DecidableEq I]
    (f : ∀ i, E i ⟶ᵥ F i) (p : Point X) :
    (prodTensor f).fiber p = Tensor.lin (fun i => (f i).fiber p) := by
  rw [Subsingleton.elim fin (Fintype.ofFinite I), Subsingleton.elim dec (Classical.typeDecidableEq I)]
  rfl

theorem prodTensor_fiber_vec [Fintype I] (f : ∀ i, E i ⟶ᵥ F i)
    (p : Point X) (v : ∀ i, (E i).Fiber p) :
    (prodTensor f).fiber p (Tensor.vec v) = Tensor.vec (fun i => (f i).fiber p (v i)) := by
  classical
  rw [prodTensor_fiber]
  exact Tensor.lin_vec _ v

theorem prodTensor_ext [Fintype I] {Z : VB X} {f g : VB.prodTensor E ⟶ᵥ Z}
    (h : ∀ (p : Point X) (v : ∀ i, (E i).Fiber p),
      f.fiber p (Tensor.vec v) = g.fiber p (Tensor.vec v)) :
    f = g :=
  ext fun p => Tensor.ext_vec (h p)

variable [Finite I]

@[simp] theorem prodTensor_id (E : I → VB X) :
    prodTensor (fun i => (E i).id) = (VB.prodTensor E).id := by
  let := Fintype.ofFinite I
  exact prodTensor_ext fun p v => prodTensor_fiber_vec _ p v

theorem prodTensor_comp (g : ∀ i, F i ⟶ᵥ G i) (f : ∀ i, E i ⟶ᵥ F i) :
    prodTensor (fun i => (g i).comp (f i)) = (prodTensor g).comp (prodTensor f) := by
  let := Fintype.ofFinite I
  refine prodTensor_ext fun p v => ?_
  simp only [comp_fiber, LinearMap.comp_apply, prodTensor_fiber_vec]

end Hom

namespace Iso

variable [Finite I]

def prodTensor (f : ∀ i, E i ≃ᵥ F i) : VB.prodTensor E ≃ᵥ VB.prodTensor F where
  hom := Hom.prodTensor fun i => (f i).hom
  inv := Hom.prodTensor fun i => (f i).inv
  hom_inv := by rw [← Hom.prodTensor_comp]; simp
  inv_hom := by rw [← Hom.prodTensor_comp]; simp

@[simp] theorem prodTensor_hom (f : ∀ i, E i ≃ᵥ F i) :
    (prodTensor f).hom = Hom.prodTensor (fun i => (f i).hom) := rfl

@[simp] theorem prodTensor_inv (f : ∀ i, E i ≃ᵥ F i) :
    (prodTensor f).inv = Hom.prodTensor (fun i => (f i).inv) := rfl

theorem prodTensor_pull (f : ∀ i, E i ≃ᵥ F i) (k : AG.Hom Y X) :
    (prodTensor f).pull k = prodTensor (fun i => (f i).pull k) := rfl

end Iso
end VB

section
variable (A : Type) [CommRing A]
variable [Finite I] {P : Space} {Z : I → Space} [Over A P] [∀ i, Over A (Z i)]

/-- Künneth formula on Hom spaces along a family of projections. -/
structure HomKunneth (p : ∀ i, Hom P (Z i)) : Prop where
  over : ∀ i, (p i).IsOver A
  exists_equiv : ∀ E F : ∀ i, VB (Z i),
    ∃ e : PiTensorProduct A (fun i => E i ⟶ᵥ F i) ≃ₗ[A]
        (VB.prodTensor (fun i => (E i).pull (p i)) ⟶ᵥ VB.prodTensor (fun i => (F i).pull (p i))),
      ∀ f : ∀ i, E i ⟶ᵥ F i, e (PiTensorProduct.tprod A f) =
        VB.Hom.prodTensor (fun i => (f i).pull (p i))

variable {A} {p : ∀ i, Hom P (Z i)}

def HomKunneth.equiv (h : HomKunneth A p) (E F : ∀ i, VB (Z i)) :
    PiTensorProduct A (fun i => E i ⟶ᵥ F i) ≃ₗ[A]
      (VB.prodTensor (fun i => (E i).pull (p i)) ⟶ᵥ VB.prodTensor (fun i => (F i).pull (p i))) :=
  (h.exists_equiv E F).choose

theorem HomKunneth.equiv_tprod (h : HomKunneth A p) {E F : ∀ i, VB (Z i)}
    (f : ∀ i, E i ⟶ᵥ F i) :
    h.equiv E F (PiTensorProduct.tprod A f) =
      VB.Hom.prodTensor (fun i => (f i).pull (p i)) :=
  (h.exists_equiv E F).choose_spec f

end

end OAI.NumberTheory.BSD.AG
