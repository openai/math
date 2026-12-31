module

public import OAI.NumberTheory.Langlands.AG.BComplex.Tensor
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Coherence maps
-/

@[expose] public section
open TensorProduct
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.BComplex

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {σ : R →+* S} {τ : S →+* T}
variable {P P' : BComplex R} {Q Q' : BComplex S} {Z Z' : BComplex T}

section comm
variable (A B : BComplex R)

def swap : (A.M ⊗[R] B.M) →ₗ[R] (B.M ⊗[R] A.M) :=
  (TensorProduct.comm R A.M B.M).toLinearMap.comp
    (TensorProduct.lift (A.join fun i => TensorProduct.curry
      (TensorProduct.map LinearMap.id (if i % 2 = 0 then LinearMap.id else B.sign))))

lemma swap_tmul {n x} (h : A.Deg n x) (y) :
    swap A B (x ⊗ₜ y) = (if n % 2 = 0 then y else B.sign y) ⊗ₜ x := by
  simp [swap,h.join]
  split <;> simp

/-- Symmetry -/
def comm : Hom (A.tensor B) (B.tensor A) where
  m := swap A B
  p_m i z := by
    induction z using tensorInd₂ A B with
    | mem n m x y h g =>
      rw [(h.tensor g).p,apply_ite (swap A B),swap_tmul _ _ h,map_zero]
      by_cases e : n % 2 = 0
      · rw [ite_eq_left e,(g.tensor h).p,add_comm m]
      · rw [ite_eq_right e,(g.signed.tensor h).p,add_comm m]
    | add => simp [*]
  d_m z := by
    induction z using tensorInd A B with
    | mem n x y h =>
      rw [swap_tmul _ _ h,d_tmul,d_tmul,map_add,swap_tmul _ _ h.d,swap_tmul _ _ h.signed,h.sign]
      split_ifs <;> first | omega | simp [tmul_neg,neg_tmul,add_comm]
    | add => simp [*]

lemma comm_tmul {n x} (h : A.Deg n x) (y) :
    (comm A B).m (x ⊗ₜ y) = (if n % 2 = 0 then y else B.sign y) ⊗ₜ x :=
  swap_tmul _ _ h y

lemma comm_comm : (comm B A).comp (comm A B) = (A.tensor B).id := by
  apply map_ext
  intro z
  induction z using tensorInd₂ A B with
  | mem n m x y h g =>
    rw [id_m,LinearMap.id_apply,comp_m,comm_tmul _ _ h]
    by_cases e : n % 2 = 0
    · rw [ite_eq_left e,comm_tmul _ _ g,h.sign]
      simp [e]
    · rw [ite_eq_right e,comm_tmul _ _ g.signed,h.sign,g.sign,ite_eq_right e]
      split <;> simp [tmul_neg,neg_tmul]
  | add _ _ i j => rw [map_add,i,j,map_add]

lemma isEqv_comm : (comm A B).IsEqv :=
  ⟨comm B A, Rel.of (comm_comm ..), Rel.of (comm_comm ..)⟩

lemma comm_nat (f : Map σ P Q) (g : Map σ P' Q') :
    (comm Q Q').comp (f.tensor g) ≈ₕ (g.tensor f).comp (comm P P') := by
  apply rel_ext
  intro z
  induction z using tensorInd P P' with
  | mem n x y h =>
    rw [comp_m,comp_m,tensor_m,comm_tmul _ _ (h.map f),comm_tmul _ _ h,tensor_m]
    split <;> simp
  | add _ _ i j => rw [map_add,i,j,map_add]
end comm

section assoc
variable (A B C : BComplex R)

@[elab_as_elim] lemma tensorInd₃ {motive : ((A.M ⊗[R] B.M) ⊗[R] C.M) → Prop} (x)
    (mem : ∀ n m x y z, A.Deg n x → B.Deg m y → motive ((x ⊗ₜ y) ⊗ₜ z))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x := by
  induction x with
  | tmul x y =>
    induction x using tensorInd₂ A B with
    | mem => exact mem _ _ _ _ _ ‹_› ‹_›
    | add => rw [add_tmul]; exact add _ _ ‹_› ‹_›
  | add => exact add _ _ ‹_› ‹_›

lemma sign_tmul (x y) : (A.tensor B).sign (x ⊗ₜ y) = A.sign x ⊗ₜ B.sign y := by
  induction x using A.inductionOn with
  | deg n x h =>
    induction y using B.inductionOn with
    | deg m y g =>
      rw [(h.tensor g).sign,h.sign,g.sign]
      split_ifs <;> first | omega | simp [tmul_neg,neg_tmul]
    | add => simp [tmul_add, *]
  | add => simp [add_tmul, *]

def assocM := (TensorProduct.assoc R A.M B.M C.M).toLinearMap
lemma assocM_tmul (x y z) :
    assocM A B C ((x ⊗ₜ y) ⊗ₜ z) = x ⊗ₜ (y ⊗ₜ z) := by simp [assocM]

/-- Associator -/
def assoc : Hom ((A.tensor B).tensor C) (A.tensor (B.tensor C)) where
  m := assocM A B C
  p_m i z := by
    induction z using tensorInd₃ A B C with
    | mem n m x y z h g =>
      rw [assocM_tmul,p_tmul _ _ h,p_tmul _ _ g,p_tmul _ _ (h.tensor g),assocM_tmul,
        show i-n-m=i-(n+m) by omega]
    | add _ _ i j => rw [map_add,map_add,i,j,map_add,map_add]
  d_m z := by
    induction z using tensorInd₃ A B C with
    | mem =>
      rw [assocM_tmul,d_tmul,d_tmul,d_tmul,d_tmul,sign_tmul,add_tmul,map_add,map_add,
        assocM_tmul,assocM_tmul,assocM_tmul,tmul_add,add_assoc]
    | add _ _ i j => rw [map_add,map_add,i,j,map_add,map_add]

lemma isEqv_assoc : (assoc A B C).IsEqv :=
  isEqv_of_bijective (TensorProduct.assoc R A.M B.M C.M).bijective

lemma assoc_tmul (x y z) : (assoc A B C).m ((x ⊗ₜ y) ⊗ₜ z) = x ⊗ₜ (y ⊗ₜ z) :=
  assocM_tmul ..

lemma assoc_nat {P'' : BComplex R} {Q'' : BComplex S}
    (f : Map σ P Q) (g : Map σ P' Q') (j : Map σ P'' Q'') :
    (assoc _ _ _).comp ((f.tensor g).tensor j) ≈ₕ
      (f.tensor (g.tensor j)).comp (assoc _ _ _) := by
  apply rel_ext
  intro z
  induction z using tensorInd₃ P P' P'' with
  | mem => rw [comp_m,tensor_m,tensor_m,assoc_tmul,comp_m,assoc_tmul,tensor_m,tensor_m]
  | add _ _ i j => rw [map_add,i,j,map_add]
end assoc

section

/-- Unit -/
abbrev unit (R : Type) [CommRing R] := single (ModuleCat.of R R) 0

lemma deg_unit (r : R) : (unit R).Deg 0 r := by simp [Deg,unit,single]

/-- Left unit map -/
def lun (P : BComplex R) : Hom P ((unit R).tensor P) where
  m := TensorProduct.mk R R P.M 1
  p_m i x := by rw [mk_apply,p_tmul _ _ (deg_unit _),sub_zero]; rfl
  d_m x := by
    rw [mk_apply,d_tmul,(deg_unit _).sign,ite_eq_left (by decide)]
    change (0 : R) ⊗ₜ x + _ = 1 ⊗ₜ P.d x
    rw [zero_tmul,zero_add]

lemma isEqv_lun : (lun P).IsEqv :=
  isEqv_of_bijective (TensorProduct.lid R P.M).symm.bijective

lemma lun_nat (e : Map σ (unit R) (unit S)) (he : e.m 1 = 1) (f : Map σ P Q) :
    (e.tensor f).comp (lun P) ≈ₕ (lun Q).comp f := by
  apply rel_ext
  intro x
  rw [comp_m]
  change (e.tensor f).m ((1 : R) ⊗ₜ x) = 1 ⊗ₜ f.m x
  rw [tensor_m,he]

end
end OAI.NumberTheory.Langlands.AG.BComplex
