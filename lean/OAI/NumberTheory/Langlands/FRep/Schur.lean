module

public import OAI.NumberTheory.Langlands.FRep.Subrep
public import OAI.NumberTheory.Langlands.FRep.FRepClass
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Schur functors

We use the following generality: any `s : Perm (Fin n) → ℤ` gives a functor by
taking the image of the corresponding element of the group ring on the tensor power.
This includes the usual Schur functors in characteristic zero (Young symmetrizers).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open PiTensorProduct
open scoped TensorProduct
open _root_.Equiv (Perm)

variable {k : Type} [Field k] {G H : Type*} [Group G] [Group H]
  (X Y : FRep k G) (n m : ℕ)

/-- Tensor power. -/
@[instance_reducible] def tensorPower : FRep k G :=
  of (W := ⨂[k] _ : Fin n, X)
    { toFun := fun g => PiTensorProduct.map fun _ => X.ρ g
      map_one' := by rw [map_one]; exact PiTensorProduct.map_one
      map_mul' := fun g h => by rw [map_mul]; exact PiTensorProduct.map_mul _ _ }

theorem ρ_tensorPower (g : G) :
    (X.tensorPower n).ρ g = PiTensorProduct.map fun _ => X.ρ g := rfl

theorem comp_tensorPower (f : H →* G) :
    (X.tensorPower n).comp f = (X.comp f).tensorPower n := rfl

theorem tensorPower_zero : (X.tensorPower 0).Iso 1 := by
  refine ⟨Equiv.mkOf _ _ (isEmptyEquiv _) fun g x => ?_⟩
  rw [ρ_tensorPower]
  induction x using PiTensorProduct.induction_on with
  | smul_tprod =>
    simp only [map_smul]
    rw [map_tprod, isEmptyEquiv_apply_tprod, isEmptyEquiv_apply_tprod]
    rfl
  | add _ _ h h' => rw [map_add, map_add, h, h', map_add, map_add]

theorem tensorPower_one : (X.tensorPower 1).Iso X := by
  refine ⟨Equiv.mkOf _ _ (subsingletonEquiv 0) fun g x => ?_⟩
  rw [ρ_tensorPower]
  induction x using PiTensorProduct.induction_on with
  | smul_tprod =>
    simp only [map_smul]
    rw [map_tprod, subsingletonEquiv_apply_tprod, subsingletonEquiv_apply_tprod]
  | add _ _ h h' => rw [map_add, map_add, h, h', map_add, map_add]

theorem tensorPower_add :
    (X.tensorPower (n + m)).Iso ((X.tensorPower n).tensor (X.tensorPower m)) := by
  refine ⟨Equiv.mkOf _ _ ((reindex _ _ finSumFinEquiv.symm).trans (tmulEquiv _ _).symm)
    fun g x => ?_⟩
  rw [ρ_tensorPower]
  induction x using PiTensorProduct.induction_on with
  | smul_tprod =>
    simp only [map_smul, LinearEquiv.trans_apply, ρ_tensor, ρ_tensorPower]
    rw [map_tprod, reindex_tprod, reindex_tprod, tmulEquiv_symm_apply, tmulEquiv_symm_apply,
      TensorProduct.map_tmul, map_tprod, map_tprod]
  | add _ _ h h' => rw [map_add, map_add, h, h', map_add, map_add]

@[simp] theorem cl_tensorPower : (X.tensorPower n).cl = X.cl ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact X.tensorPower_zero.cl
  | succ n ih => rw [(X.tensorPower_add n 1).cl, cl_tensor, X.tensorPower_one.cl, ih, pow_succ]

variable {X Y}

def Hom.tensorPower (u : X.Hom Y) : (X.tensorPower n).Hom (Y.tensorPower n) where
  __ := PiTensorProduct.map fun _ => u.toLinearMap
  isIntertwining' g := by
    rw [ρ_tensorPower, ρ_tensorPower, ← map_comp, ← map_comp]
    simp only [u.isIntertwining']

def Equiv.tensorPower (e : X.Equiv Y) : (X.tensorPower n).Equiv (Y.tensorPower n) :=
  Representation.Equiv.mk (PiTensorProduct.congr fun _ => e.toLinearEquiv)
    (Hom.tensorPower n e.toIntertwiningMap).isIntertwining'

theorem Iso.tensorPower : X.Iso Y → (X.tensorPower n).Iso (Y.tensorPower n)
  | ⟨e⟩ => ⟨e.tensorPower n⟩

variable (X)

def tensorPowerPerm : Perm (Fin n) →* (X.tensorPower n).Hom (X.tensorPower n) where
  toFun σ := Hom.mk' _ _ (reindex _ _ σ).toLinearMap fun g x => by
    rw [ρ_tensorPower]
    exact (map_reindex (fun _ => X.ρ g) σ x).symm
  map_one' := DFunLike.ext _ _ fun x => by
    change reindex _ _ (Equiv.refl _) x = x
    rw [reindex_refl]; rfl
  map_mul' σ τ := DFunLike.ext _ _ fun x => (reindex_reindex τ σ x).symm

variable {n}

theorem tensorPowerPerm_apply (σ : Perm (Fin n)) (x : X.tensorPower n) :
    X.tensorPowerPerm n σ x = reindex _ _ σ x := rfl

variable {X} in
theorem Hom.tensorPower_perm (u : X.Hom Y) (σ : Perm (Fin n)) (x) :
    u.tensorPower n (X.tensorPowerPerm n σ x) = Y.tensorPowerPerm n σ (u.tensorPower n x) :=
  map_reindex (fun _ => u.toLinearMap) σ x

variable (s : Perm (Fin n) → ℤ)

/-- Operator given by integral linear combination of permutations. -/
def schurOp : (X.tensorPower n).Hom (X.tensorPower n) :=
  ∑ σ, s σ • X.tensorPowerPerm n σ

theorem schurOp_apply (x) :
    X.schurOp s x = ∑ σ, s σ • X.tensorPowerPerm n σ x := by
  rw [schurOp, Representation.IntertwiningMap.sum_apply]
  rfl

/-- Image representation (includes Schur functors in characteristic zero). -/
@[instance_reducible] def schur : FRep k G :=
  (X.tensorPower n).sub (X.schurOp s).range

theorem schur_embeds : (X.schur s).Embeds (X.tensorPower n) := embeds_sub ..

theorem schur_subquotient : (X.schur s).IsSubquotient (X.tensorPower n) :=
  (X.schur_embeds s).isSubquotient

theorem comp_schur (f : H →* G) :
    (X.schur s).comp f = (X.comp f).schur s := by
  have he : (X.comp f).schurOp s = (X.schurOp s).restrict f := by
    apply DFunLike.ext
    intro x
    change _ = X.schurOp s x
    rw [schurOp_apply, schurOp_apply]; rfl
  unfold schur
  rw [he]; rfl

variable {X}

theorem Hom.tensorPower_schurOp (u : X.Hom Y) (x) :
    u.tensorPower n (X.schurOp s x) = Y.schurOp s (u.tensorPower n x) := by
  rw [schurOp_apply, schurOp_apply, map_sum]
  simp only [map_zsmul, Hom.tensorPower_perm]

def Hom.schur (u : X.Hom Y) : (X.schur s).Hom (Y.schur s) :=
  (u.tensorPower n).mapSub _ _ (by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (u.tensorPower_schurOp s x).symm⟩)

def Equiv.schur (e : X.Equiv Y) : (X.schur s).Equiv (Y.schur s) :=
  (Hom.schur s e.toIntertwiningMap).ofBijective (by
    refine ⟨fun x y h => Subtype.ext ((e.tensorPower n).injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨_, y, rfl⟩
    obtain ⟨x, rfl⟩ := (e.tensorPower n).surjective y
    exact ⟨⟨_, x, rfl⟩, Subtype.ext (Hom.tensorPower_schurOp s e.toIntertwiningMap x)⟩)

theorem Iso.schur : X.Iso Y → (X.schur s).Iso (Y.schur s)
  | ⟨e⟩ => ⟨e.schur s⟩

def Class.schur (x : Class k G) := (x.out.schur s).cl

variable (X)

@[simp] theorem cl_schur : (X.schur s).cl = X.cl.schur s :=
  (X.out_cl.symm.schur s).cl

theorem Class.comp_schur (x : Class k G) (f : H →* G) :
    (x.schur s).comp f = (x.comp f).schur s := by
  cases x
  simp only [← cl_comp, ← cl_schur, FRep.comp_schur]

end OAI.NumberTheory.Langlands.FRep
