module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Ops
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Structural isomorphisms for tensor

Unit, associativity, shuffle, tensor product of pairings.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace DG
open Function
open scoped TensorProduct

variable {R S : Type} [CommRing R] [CommRing S]
  {A B C D : DG} {i j k : ℤ} [Module R A] [Module R B]
  [A.Linear R] [B.Linear R] [Module R C] [Module R D] [C.Linear R] [D.Linear R]

namespace tensor

variable (R A B C)

def assoc : (tensor R (tensor R A B) C).Hom (tensor R A (tensor R B C)) := by
  let e : tensor R (tensor R A B) C →+ tensor R A (tensor R B C) :=
    (TensorProduct.assoc R A B C).toLinearMap.toAddMonoidHom
  have h (x y z) :
      e (tmul R _ _ (tmul R A B x y) z) = tmul R _ _ x (tmul R _ _ y z) :=
    TensorProduct.assoc_tmul x y z
  refine .mkZero e ?_ ?_
  · intro i t dt
    refine deg_induction dt ?_ ?_
    · rintro i j rfl x z dx dz
      refine deg_induction dx ?_ ?_
      · rintro k l rfl u v du dv
        rw [h,add_assoc]
        exact (tmul R _ _).deg du ((tmul R _ _).deg dv dz)
      · intro x y _ _ p q
        rw [map_add,AddMonoidHom.add_apply,map_add]
        exact p.add q
    · intro x y _ _ p q
      rw [map_add]
      exact p.add q
  · intro t
    induction t using induction with
    | tmul x z =>
      induction x using induction with
      | tmul => simp [h,add_assoc]
      | add x y p q => rw [map_add,AddMonoidHom.add_apply]; rw [map_add,map_add,map_add,p,q,map_add]
    | add _ _ p q => simp [p,q]

@[simp] theorem assoc_tmul (x y z) :
    assoc R A B C (tmul R _ _ (tmul R _ _ x y) z) = tmul R _ _ x (tmul R _ _ y z) :=
  TensorProduct.assoc_tmul x y z

theorem assoc_linear : (assoc R A B C).Linear R :=
  map_smul (TensorProduct.assoc R A B C)

theorem bijective_assoc : Bijective (assoc R A B C) :=
  (TensorProduct.assoc R A B C).bijective

def unassoc : (tensor R A (tensor R B C)).Hom (tensor R (tensor R A B) C) :=
  (assoc R A B C).inverse (bijective_assoc R A B C)

theorem unassoc_linear : (unassoc R A B C).Linear R :=
  Hom.Linear.inverse (assoc_linear R A B C) (bijective_assoc ..)

@[simp] theorem unassoc_assoc (t) : unassoc R A B C (assoc R A B C t) = t :=
  (assoc R A B C).inverse_apply (bijective_assoc ..) t

@[simp] theorem assoc_unassoc (t) : assoc R A B C (unassoc R A B C t) = t :=
  (assoc R A B C).apply_inverse (bijective_assoc ..) t

theorem bijective_unassoc : Bijective (unassoc R A B C) :=
  bijective_iff_has_inverse.mpr ⟨_,assoc_unassoc R A B C,unassoc_assoc R A B C⟩

@[simp] theorem unassoc_tmul (x y z) :
    unassoc R A B C (tmul R _ _ x (tmul R _ _ y z)) = tmul R _ _ (tmul R _ _ x y) z := by
  rw [← assoc_tmul,unassoc_assoc]

/-- Interchange the first two factors. -/
def inter : (tensor R A (tensor R B C)).Hom (tensor R B (tensor R A C)) :=
  (assoc R _ _ _).comp ((mapLeft R C _ (swap_linear R A B)).comp (unassoc R _ _ _))

theorem inter_linear : (inter R A B C).Linear R :=
  ((assoc_linear R B A C).comp
    ((mapLeft_linear R C _ (swap_linear R A B)).comp (unassoc_linear R A B C)) : _)

theorem inter_tmul_left {x} (hx : A.Deg i x) (y z) :
    inter R A B C (tmul R _ _ x (tmul R _ _ y z)) =
      tmul R _ _ (B.par i y) (tmul R _ _ x z) := by
  simp [inter,Pair.flip_left _ hx]

theorem inter_tmul_right {y} (hy : B.Deg i y) (x z) :
    inter R A B C (tmul R _ _ x (tmul R _ _ y z)) =
      tmul R _ _ y (tmul R _ _ (A.par i x) z) := by
  simp [inter,Pair.flip_right _ hy]

@[simp] theorem inter_inter (t) : inter R B A C (inter R A B C t) = t := by
  induction t using degree_induction with
  | deg i j x y hx hy =>
    clear hy
    induction y using induction with
    | tmul => rw [inter_tmul_left _ _ _ _ hx,inter_tmul_right _ _ _ _ hx,par_par]
    | add _ _ p q => simp [p,q]
  | add _ _ p q => simp [p,q]

variable (D)

def shuffle :
    (tensor R (tensor R A B) (tensor R C D)).Hom (tensor R (tensor R A C) (tensor R B D)) :=
  (unassoc R _ _ _).comp ((mapRight R A _ (inter_linear R B C D)).comp (assoc R _ _ _))

theorem shuffle_linear : (shuffle R A B C D).Linear R :=
  ((unassoc_linear R A C (tensor R B D)).comp
    ((mapRight_linear R A _ (inter_linear R B C D)).comp
      (assoc_linear R A B (tensor R C D))) : _)

theorem shuffle_tmul_left {y} (hy : B.Deg i y) (x z w) :
    shuffle R A B C D (tmul R _ _ (tmul R _ _ x y) (tmul R _ _ z w)) =
      tmul R _ _ (tmul R _ _ x (C.par i z)) (tmul R _ _ y w) := by
  simp [shuffle,inter_tmul_left _ _ _ _ hy]

theorem shuffle_tmul_right {z} (hz : C.Deg i z) (x y w) :
    shuffle R A B C D (tmul R _ _ (tmul R _ _ x y) (tmul R _ _ z w)) =
      tmul R _ _ (tmul R _ _ x z) (tmul R _ _ (B.par i y) w) := by
  simp [shuffle,inter_tmul_right _ _ _ _ hz]

@[simp] theorem shuffle_shuffle (t) :
    shuffle R A C B D (shuffle R A B C D t) = t := by
  obtain ⟨t,rfl⟩ := (bijective_unassoc R A B (tensor R C D)).2 t
  simp only [shuffle,Hom.comp_apply,assoc_unassoc]
  congr 1
  induction t using induction with
  | tmul => simp
  | add _ _ p q => simp [p,q]

def lid : (tensor R (single R) A).Hom A :=
  (A.smulPair R).liftTensor (A.smulPair_bilinear R).balanced

def rid : (tensor R A (single R)).Hom A :=
  (lid R A).comp (swap R _ _)

theorem lid_linear : (lid R A).Linear R :=
  (A.smulPair_bilinear R).linear_liftTensor

theorem rid_linear : (rid R A).Linear R :=
  ((lid_linear R A).comp (swap_linear R A (single R)) : _)

@[simp] theorem lid_tmul (r x) : lid R A (tmul R _ _ r x) = (r : R) • x := by
  simp [lid]

@[simp] theorem rid_tmul (x r) : rid R A (tmul R _ _ x r) = (r : R) • x := by
  rw [rid,Hom.comp_apply,swap_tmul_right _ _ _ (single_deg ..),lid_tmul]
  rfl

@[simp] theorem tmul_one_lid (t) : tmul R (single R) A (1:R) (lid R A t) = t := by
  induction t using induction with
  | tmul r x =>
    rw [lid_tmul,(tmul_bilinear ..).smul_right,← smul_tmul]
    have e : (r:R) • (show single R from (1:R)) = r := mul_one (r:R)
    rw [e]
  | add _ _ p q => simp [p,q]

theorem bijective_lid : Bijective (lid R A) :=
  bijective_iff_has_inverse.mpr ⟨_,tmul_one_lid R A,fun x => by rw [lid_tmul,one_smul]⟩

theorem bijective_rid : Bijective (rid R A) :=
  (bijective_lid R A).comp (bijective_swap ..)

@[simp] theorem tmul_rid_one (t) : tmul R A (single R) (rid R A t) (1:R) = t := by
  apply (bijective_rid ..).1
  rw [rid_tmul,one_smul]

end tensor

namespace Pair

open tensor

variable {A' B' C' : DG} [Module R A'] [Module R B'] [Module R C']
  [A'.Linear R] [B'.Linear R] [C'.Linear R]

variable (R) (p : A.Pair B C) (q : A'.Pair B' C') (hp : p.Bilinear R) (hq : q.Bilinear R)

/-- Tensor product of pairings. -/
def tensor : (tensor R A A').Pair (tensor R B B') (tensor R C C') :=
  (tmul R _ _).post ((mapL₀ R _ _ hp.linear_liftTensor hq.linear_liftTensor).comp
    (shuffle R A A' B B'))

theorem tensor_bilinear : (p.tensor R q hp hq).Bilinear R :=
  (tmul_bilinear ..).post ((mapL₀_linear R _ _ hp.linear_liftTensor hq.linear_liftTensor).comp
    (shuffle_linear R A A' B B') : _)

theorem tensor_tmul_left {x'} (hx : A'.Deg i x') (x y y') :
    p.tensor R q hp hq (tmul R _ _ x x') (tmul R _ _ y y') =
      tmul R _ _ (p x (B.par i y)) (q x' y') := by
  simp [tensor,shuffle_tmul_left _ _ _ _ _ hx]

theorem tensor_tmul_right {y} (hy : B.Deg i y) (x x' y') :
    p.tensor R q hp hq (tmul R _ _ x x') (tmul R _ _ y y') =
      tmul R _ _ (p x y) (q (A'.par i x') y') := by
  simp [tensor,shuffle_tmul_right _ _ _ _ _ hy]

variable {p}

theorem tensor_bilinear_left [Module S A] [Module S B] [Module S C]
    [SMulCommClass R S A] [SMulCommClass R S B] [SMulCommClass R S C] [B.Linear S]
    (h : p.Bilinear S) : (p.tensor R q hp hq).Bilinear S where
  smul_left s x y := by
    induction x using tensor.degree_induction with
    | deg _ _ _ _ _ hx =>
      induction y using tensor.induction with
      | tmul => rw [← smul_tmul,tensor_tmul_left _ _ _ _ _ hx,tensor_tmul_left _ _ _ _ _ hx,
          h.smul_left,smul_tmul]
      | add _ _ a b => simp [a,b,smul_add]
    | add _ _ a b => simp [a,b,smul_add]
  smul_right s x y := by
    induction x using tensor.degree_induction with
    | deg _ _ _ _ _ hx =>
      induction y using tensor.induction with
      | tmul => rw [← smul_tmul,tensor_tmul_left _ _ _ _ _ hx,tensor_tmul_left _ _ _ _ _ hx,
          par_smul,h.smul_right,smul_tmul]
      | add _ _ a b => simp [a,b,smul_add]
    | add _ _ a b => simp [a,b,smul_add]

end Pair

end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
