module
public import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.Flat.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Stable

/-!
# Tensor operations on Cords
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open scoped TensorProduct
open ExtQ Function

namespace ExtQ

variable {k : Type} [Field k] [CharZero k]
variable {A B C V W : Type}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  [AddCommGroup C] [Module ℚ C] [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- Tensor product of linear maps over the extension. -/
def boxMap (f : k ⊗[ℚ] A →ₗ[k] k ⊗[ℚ] V) (g : k ⊗[ℚ] B →ₗ[k] k ⊗[ℚ] W) :
    k ⊗[ℚ] (A ⊗[ℚ] B) →ₗ[k] k ⊗[ℚ] (V ⊗[ℚ] W) :=
  (cross k _ _).toLinearMap ∘ₗ TensorProduct.map f g ∘ₗ (cross k _ _).symm.toLinearMap

theorem boxMap_pair (f : k ⊗[ℚ] A →ₗ[k] k ⊗[ℚ] V) (g : k ⊗[ℚ] B →ₗ[k] k ⊗[ℚ] W) (x y) :
    boxMap f g (pair k x y) = pair k (f x) (g y) := by simp [boxMap]

theorem pair_ext {M : Type} [AddCommGroup M] [Module k M]
    {f g : k ⊗[ℚ] (A ⊗[ℚ] B) →ₗ[k] M}
    (h : ∀ x y, f (pair k x y) = g (pair k x y)) : f = g := by
  apply LinearMap.ext; intro x
  induction x using induction_pair with
  | pair => exact h _ _
  | add => simp [*]

theorem boxMap_bc (f : A →ₗ[ℚ] V) (g : B →ₗ[ℚ] W) :
    boxMap (f.baseChange k) (g.baseChange k) = (TensorProduct.map f g).baseChange k :=
  pair_ext (fun _ _ => by rw [boxMap_pair, map_pair])

theorem assoc_pair (x y z) :
    (TensorProduct.assoc ℚ A B C).toLinearMap.baseChange k (pair k (pair k x y) z) =
      pair k x (pair k y z) := by
  induction x using induction_emb with
  | add | smul => simp [*]
  | emb =>
    induction y using induction_emb <;> simp [*]
    induction z using induction_emb <;> simp [*]

theorem comm_pair (x y) :
    (TensorProduct.comm ℚ A B).toLinearMap.baseChange k (pair k x y) = pair k y x := by
  induction x using induction_emb with
  | add | smul => simp [*]
  | emb => induction y using induction_emb <;> simp [*]

theorem lid_pair (q x) :
    (TensorProduct.lid ℚ A).toLinearMap.baseChange k (pair k q x) = aug k q • x := by
  induction q using induction_emb <;> simp [*, add_smul, mul_smul]
  induction x using induction_emb <;> simp [*]
  · rw [Rat.cast_smul_eq_qsmul]
  · exact smul_comm ..

theorem rid_pair (x q) :
    (TensorProduct.rid ℚ A).toLinearMap.baseChange k (pair k x q) = aug k q • x := by
  induction q using induction_emb <;> simp [*, add_smul, mul_smul]
  induction x using induction_emb <;> simp [*]
  · rw [Rat.cast_smul_eq_qsmul]
  · exact smul_comm ..

theorem rTensor_pair (f : A →ₗ[ℚ] V) (x y) :
    (f.rTensor B).baseChange k (pair k x y) = pair k (f.baseChange k x) y := by
  simpa [LinearMap.rTensor] using map_pair f LinearMap.id x y

theorem lTensor_pair (g : B →ₗ[ℚ] W) (x y) :
    (g.lTensor A).baseChange k (pair k x y) = pair k x (g.baseChange k y) := by
  simpa [LinearMap.lTensor] using map_pair LinearMap.id g x y

end ExtQ

namespace Cord
variable {G : Mesh} {A B X Y Z : Cord G}

theorem tensor_fly (X Y : Cord G) {v w} (e : G.E v w) (x y) :
    (X.tensor Y).fly e (pair ℂ x y) = pair ℂ (X.fly e x) (Y.fly e y) := by
  simp [tensor]

theorem pair_mk (X Y : Cord G) :
    X.Pair Y (X.tensor Y) (fun _ => TensorProduct.mk ..) where
  comm e x y := (tensor_fly X Y e x y).symm

theorem Pair.lift {f} (hf : X.Pair Y Z f) :
    (X.tensor Y).Hom Z (fun v => TensorProduct.lift (f v)) where
  comm {v w} e t := by
    change ℂ ⊗[ℚ] (X v ⊗[ℚ] Y v) at t
    induction t using induction_pair with
    | pair => erw [tensor_fly, lift_pair, lift_pair, hf.comm]
    | add => simp [*]

theorem Hom.curry {f} (hf : (X.tensor Y).Hom Z f) :
    X.Pair Y Z (fun v => TensorProduct.curry (f v)) :=
  (pair_mk X Y).compr₂ hf

theorem hom_of_curry {f} (hf : X.Pair Y Z (fun v => TensorProduct.curry (f v))) :
    (X.tensor Y).Hom Z f :=
  hf.lift.congr_apply fun v t => by
    change X v ⊗[ℚ] Y v at t
    induction t with
    | tmul => erw [TensorProduct.lift.tmul, TensorProduct.curry_apply]
    | add => simp [*]

theorem Hom.tensor {f g} (hf : X.Hom A f) (hg : Y.Hom B g) :
    (X.tensor Y).Hom (A.tensor B) (fun v => TensorProduct.map (f v) (g v)) := by
  apply hom_of_curry
  exact ((pair_mk A B).compl₁₂ hf hg).congr_apply
    fun v x y => by erw [TensorProduct.curry_apply, TensorProduct.map_tmul]

theorem Over.tensor {f g} (hf : X.Over A f) (hg : Y.Over B g) :
    (X.tensor Y).Over (A.tensor B) (fun v => TensorProduct.congr (f v) (g v)) :=
  Hom.tensor hf hg

theorem Fixed.tmul {x y} (hx : X.Fixed x) (hy : Y.Fixed y) :
    (X.tensor Y).Fixed (fun v => x v ⊗ₜ[ℚ] y v) :=
  (pair_mk X Y).fixed hx hy

theorem Hom.rTensor {f} (hf : X.Hom Y f) (Z : Cord G) :
    (X.tensor Z).Hom (Y.tensor Z) (fun v => (f v).rTensor (Z v)) :=
  hf.tensor (hom_id Z)

theorem Hom.lTensor {f} (hf : X.Hom Y f) (Z : Cord G) :
    (Z.tensor X).Hom (Z.tensor Y) (fun v => (f v).lTensor (Z v)) :=
  (hom_id Z).tensor hf

theorem Seq.rTensor {i p} (h : X.Seq Y Z i p) (A : Cord G) :
    (X.tensor A).Seq (Y.tensor A) (Z.tensor A)
      (fun v => (i v).rTensor (A v)) (fun v => (p v).rTensor (A v)) where
  left := h.left.rTensor A
  right := h.right.rTensor A
  inj v := Module.Flat.rTensor_preserves_injective_linearMap _ (h.inj v)
  ex v := Module.Flat.rTensor_exact _ (h.ex v)
  surj v := LinearMap.rTensor_surjective _ (h.surj v)

theorem Seq.lTensor {i p} (h : X.Seq Y Z i p) (A : Cord G) :
    (A.tensor X).Seq (A.tensor Y) (A.tensor Z)
      (fun v => (i v).lTensor (A v)) (fun v => (p v).lTensor (A v)) where
  left := h.left.lTensor A
  right := h.right.lTensor A
  inj v := Module.Flat.lTensor_preserves_injective_linearMap _ (h.inj v)
  ex v := Module.Flat.lTensor_exact _ (h.ex v)
  surj v := LinearMap.lTensor_surjective _ (h.surj v)

/-! ## Constraints -/

theorem over_lid (X : Cord G) :
    ((unit G).tensor X).Over X (fun _ => TensorProduct.lid ..) :=
  (pair_lsmul X).lift

theorem over_rid (X : Cord G) :
    (X.tensor (unit G)).Over X (fun _ => TensorProduct.rid ..) :=
  (pair_lsmul X).flip.lift

theorem over_comm (X Y : Cord G) :
    (X.tensor Y).Over (Y.tensor X) (fun _ => TensorProduct.comm ..) :=
  (pair_mk Y X).flip.lift

theorem over_assoc (X Y Z : Cord G) :
    ((X.tensor Y).tensor Z).Over (X.tensor (Y.tensor Z)) (fun _ => TensorProduct.assoc ..) where
  comm {v w} e t := by
    change ℂ ⊗[ℚ] ((X v ⊗[ℚ] Y v) ⊗[ℚ] Z v) at t
    induction t using induction_pair with
    | pair xy z =>
      erw [tensor_fly]
      induction xy using induction_pair with
      | pair => erw [tensor_fly, assoc_pair, assoc_pair, tensor_fly, tensor_fly]; rfl
      | add => simp [*]
    | add => simp [*]

theorem over_twist_tensor_twist (X Y : Cord G) (a b c) (h : a+b=c) :
    ((X.twist a).tensor (Y.twist b)).Over ((X.tensor Y).twist c)
      (fun _ => .refl _ _) := by
  apply hom_of_curry
  exact (pair_mk X Y).twist a b c h

theorem over_twist_tensor (X Y : Cord G) (a) :
    ((X.twist a).tensor Y).Over ((X.tensor Y).twist a) (fun _ => .refl _ _) := by
  apply hom_of_curry
  exact (pair_mk X Y).twistLeft a

theorem over_tensor_twist (X Y : Cord G) (b) :
    (X.tensor (Y.twist b)).Over ((X.tensor Y).twist b) (fun _ => .refl _ _) := by
  apply hom_of_curry
  exact (pair_mk X Y).twistRight b

theorem over_tate_left (X : Cord G) (a) :
    ((tate G a).tensor X).Over (X.twist a) (fun _ => TensorProduct.lid ..) :=
  (over_twist_tensor _ _ _).trans ((over_lid X).twist a)

theorem over_tate_right (X : Cord G) (a) :
    (X.tensor (tate G a)).Over (X.twist a) (fun _ => TensorProduct.rid ..) :=
  (over_tensor_twist _ _ _).trans ((over_rid X).twist a)

theorem over_rightComm (X Y Z : Cord G) :
    ((X.tensor Y).tensor Z).Over ((X.tensor Z).tensor Y) (fun _ => TensorProduct.rightComm ..) := by
  simp only [TensorProduct.rightComm_def]
  exact ((over_assoc X Y Z).trans ((Over.refl X).tensor (over_comm Y Z))).trans
    (over_assoc X Z Y).symm

theorem over_interchange (A B X Y : Cord G) :
    ((A.tensor B).tensor (X.tensor Y)).Over ((A.tensor X).tensor (B.tensor Y))
      (fun _ => TensorProduct.tensorTensorTensorComm ..) :=
  ((over_assoc (A.tensor B) X Y).symm.trans ((over_rightComm A B X).tensor (Over.refl Y))).trans
    (over_assoc (A.tensor X) B Y)

theorem over_dualTensorHom (X Y : Cord G) :
    (X.dual.tensor Y).Over (X.homObj Y) (fun v => dualTensorHomEquiv ℚ (X v) (Y v)) :=
  (((pair_comp X (unit G) Y).pre (pair_lsmul Y).flip.curry).flip).lift

theorem hom_lcurry (X Y Z : Cord G) :
    ((X.tensor Y).homObj Z).Hom (X.homObj (Y.homObj Z))
      (fun v => TensorProduct.lcurry (.id ℚ) (X v) (Y v) (Z v)) := by
  let A := (X.tensor Y).homObj Z
  have H := ((pair_eval (X.tensor Y) Z).lift.comp (over_assoc A X Y)).curry.curry.curry.curry
  refine H.congr_apply fun v f => LinearMap.ext fun x => LinearMap.ext fun y => ?_
  rfl

theorem over_lift (X Y Z : Cord G) :
    (X.homObj (Y.homObj Z)).Over ((X.tensor Y).homObj Z)
      (fun v => TensorProduct.lift.equiv (.id ℚ) (X v) (Y v) (Z v)) := by
  let e v := TensorProduct.lift.equiv (.id ℚ) (X v) (Y v) (Z v)
  have : ((X.tensor Y).homObj Z).Over (X.homObj (Y.homObj Z)) (fun v => (e v).symm) :=
    hom_lcurry X Y Z
  exact this.symm

end Cord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
