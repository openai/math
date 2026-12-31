module

public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import OAI.NumberTheory.Langlands.FRep.Basic

/-!
## Functoriality and structural isomorphisms
-/

@[expose] public section

set_option autoImplicit false

universe u

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k l : Type} {G : Type u} {H : Type*} [Field k] [Field l] [Group G] [Group H]
  (X Y Z : FRep k G)

variable (f : H →* G) (χ ψ : G →* k)
variable {ι κ : Type} [Finite ι] [Finite κ]

/-! ### Maps -/

abbrev idHom : X.Hom X := .id _

abbrev fst : (X.prod Y).Hom X := .fst _ _ _

abbrev snd : (X.prod Y).Hom Y := .snd _ _ _

abbrev inl : X.Hom (X.prod Y) := .inl _ _ _

abbrev inr : Y.Hom (X.prod Y) := .inr _ _ _

abbrev refl : X.Equiv X := .refl _

def Hom.mk' (u : X →ₗ[k] Y) (h : ∀ g x, u (X.ρ g x) = Y.ρ g (u x)) : X.Hom Y :=
  ⟨u, fun g => LinearMap.ext (h g)⟩

@[simp] theorem Hom.mk'_apply (u : X →ₗ[k] Y) (h) (x) : mk' X Y u h x = u x := rfl

def Equiv.mkOf (u : X ≃ₗ[k] Y) (h : ∀ g x, u (X.ρ g x) = Y.ρ g (u x)) : X.Equiv Y :=
  .mk u fun g => LinearMap.ext (h g)

@[simp] theorem Equiv.mkOf_apply (u : X ≃ₗ[k] Y) (h) (x) : mkOf X Y u h x = u x := rfl

abbrev pair : X.dual →ₗ[k] X →ₗ[k] k := LinearMap.id

namespace Hom

variable {X Y Z} {W : FRep k G}

theorem comm (u : X.Hom Y) (g : G) (x : X) : u (X.ρ g x) = Y.ρ g (u x) :=
  u.isIntertwining _ _ g x

def restrict (u : X.Hom Y) : (X.comp f).Hom (Y.comp f) :=
  ⟨u.toLinearMap, fun h => u.2 (f h)⟩

@[simp] theorem restrict_apply (u : X.Hom Y) (x) : (u.restrict f) x = u x := rfl

def twist (u : X.Hom Y) : (X.twist χ).Hom (Y.twist χ) :=
  mk' _ _ u.toLinearMap fun g x => by
    change u (χ g • _) = _
    rw [map_smul, u.isIntertwining]
    rfl

@[simp] theorem twist_apply (u : X.Hom Y) (x) : (u.twist χ) x = u x := rfl

def prodMap (u : X.Hom Y) (v : Z.Hom W) : (X.prod Z).Hom (Y.prod W) :=
  mk' _ _ (u.toLinearMap.prodMap v.toLinearMap) fun g x =>
    Prod.ext (u.comm g x.1) (v.comm g x.2)

@[simp] theorem prodMap_apply (u : X.Hom Y) (v : Z.Hom W) (x) :
    u.prodMap v x = (u x.1, v x.2) := rfl

abbrev tensorMap (u : X.Hom Y) (v : Z.Hom W) : (X.tensor Z).Hom (Y.tensor W) := u.tensor v

def dualMap (u : X.Hom Y) : Y.dual.Hom X.dual :=
  mk' _ _ u.toLinearMap.dualMap fun g a =>
    LinearMap.ext (fun x => congrArg (fun y => Y.pair a y) (u.comm g⁻¹ x).symm)

@[simp] theorem dualMap_apply (u : X.Hom Y) (a : Y.dual) (x : X) :
    X.pair (u.dualMap a) x = Y.pair a (u x) := rfl

end Hom

namespace Equiv
variable {X Y Z} {W : FRep k G}

theorem comm (e : X.Equiv Y) (g : G) (x : X) : e (X.ρ g x) = Y.ρ g (e x) :=
  Hom.comm (X := X) (Y := Y) e.toIntertwiningMap g x

def restrict (e : X.Equiv Y) : (X.comp f).Equiv (Y.comp f) :=
  .mk e.toLinearEquiv fun h => e.isIntertwining' (f h)

@[simp] theorem restrict_apply (e : X.Equiv Y) (x) : (e.restrict f) x = e x := rfl

def twist (e : X.Equiv Y) : (X.twist χ).Equiv (Y.twist χ) :=
  .mk e.toLinearEquiv (Hom.twist (X := X) (Y := Y) χ e.toIntertwiningMap).2

@[simp] theorem twist_apply (e : X.Equiv Y) (x) : (e.twist χ) x = e x := rfl

def prodCongr (e : X.Equiv Y) (d : Z.Equiv W) : (X.prod Z).Equiv (Y.prod W) :=
  mkOf _ _ (e.toLinearEquiv.prodCongr d.toLinearEquiv) fun g x =>
    Prod.ext (e.comm g x.1) (d.comm g x.2)

@[simp] theorem prodCongr_apply (e : X.Equiv Y) (d : Z.Equiv W) (x) :
    e.prodCongr d x = (e x.1, d x.2) := rfl

def tensorCongr (e : X.Equiv Y) (d : Z.Equiv W) : (X.tensor Z).Equiv (Y.tensor W) :=
  .mk (TensorProduct.congr e.toLinearEquiv d.toLinearEquiv)
    (e.toIntertwiningMap.tensor d.toIntertwiningMap).2

open scoped TensorProduct in
@[simp] theorem tensorCongr_tmul (e : X.Equiv Y) (d : Z.Equiv W) (x : X) (z : Z) :
    e.tensorCongr d (x ⊗ₜ[k] z) = (e x) ⊗ₜ[k] d z := rfl

def dualMap (e : X.Equiv Y) : Y.dual.Equiv X.dual :=
  .mk e.toLinearEquiv.dualMap (Hom.dualMap (X := X) (Y := Y) e.toIntertwiningMap).2

@[simp] theorem dualMap_apply (e : X.Equiv Y) (a : Y.dual) (x : X) :
    X.pair (e.dualMap a) x = Y.pair a (e x) := rfl

end Equiv

namespace Iso
variable {X Y Z} {W : FRep k G}

theorem comp : X.Iso Y → (X.comp f).Iso (Y.comp f)
  | ⟨e⟩ => ⟨e.restrict f⟩

theorem twist : X.Iso Y → (X.twist χ).Iso (Y.twist χ)
  | ⟨e⟩ => ⟨e.twist χ⟩

theorem prod : X.Iso Y → Z.Iso W → (X.prod Z).Iso (Y.prod W)
  | ⟨e⟩, ⟨d⟩ => ⟨e.prodCongr d⟩

theorem tensor : X.Iso Y → Z.Iso W → (X.tensor Z).Iso (Y.tensor W)
  | ⟨e⟩, ⟨d⟩ => ⟨e.tensorCongr d⟩

theorem dual : X.Iso Y → X.dual.Iso Y.dual
  | ⟨e⟩ => ⟨e.dualMap.symm⟩

end Iso

/-! ### Direct sums -/

theorem prod_comm : (X.prod Y).Iso (Y.prod X) :=
  ⟨Equiv.mkOf _ _ (LinearEquiv.prodComm k X Y) fun _ _ => rfl⟩

theorem prod_assoc : ((X.prod Y).prod Z).Iso (X.prod (Y.prod Z)) :=
  ⟨Equiv.mkOf _ _ (LinearEquiv.prodAssoc k X Y Z) fun _ _ => rfl⟩

theorem prod_zero : (X.prod 0).Iso X :=
  ⟨Equiv.mkOf _ _ (LinearEquiv.prodUnique (M := X) (M₂ := Unit)) fun _ _ => rfl⟩

theorem zero_prod : ((0 : FRep k G).prod X).Iso X :=
  (prod_comm ..).trans (prod_zero X)

def Equiv.piCongr {X Y : ι → FRep k G} (e : ∀ i, (X i).Equiv (Y i)) : (pi X).Equiv (pi Y) :=
  mkOf _ _ (LinearEquiv.piCongrRight fun i => (e i).toLinearEquiv) fun g x =>
    funext fun i => (e i).comm g (x i)

@[simp] theorem Equiv.piCongr_apply {X Y : ι → FRep k G} (e : ∀ i, (X i).Equiv (Y i))
    (x : pi X) (i : ι) : piCongr e x i = e i (x i) := rfl

theorem Iso.pi {X Y : ι → FRep k G} (e : ∀ i, (X i).Iso (Y i)) : (pi X).Iso (pi Y) :=
  ⟨Equiv.piCongr fun i => Classical.choice (e i)⟩

theorem pi_option (X : Option ι → FRep k G) :
    (pi X).Iso ((X none).prod (pi (fun i => X (some i)))) :=
  ⟨Equiv.mkOf _ _ (LinearEquiv.piOptionEquivProd k (M := fun i => (X i).V)) fun _ _ => rfl⟩

theorem pi_empty [IsEmpty ι] (X : ι → FRep k G) : (pi X).Iso 0 := by
  let := Fintype.ofFinite ι
  simp

def piReindex (X : ι → FRep k G) (e : κ ≃ ι) :
    (pi X).Equiv (pi (fun j => X (e j))) :=
  Equiv.mkOf _ _ (LinearEquiv.piCongrLeft k (fun i => (X i).V) e).symm fun _ _ => rfl

@[simp] theorem piReindex_apply (X : ι → FRep k G) (e : κ ≃ ι) (x : pi X) (j : κ) :
    piReindex X e x j = x (e j) := rfl

theorem pi_reindex (X : ι → FRep k G) (e : κ ≃ ι) :
    (pi X).Iso (pi (fun j => X (e j))) := ⟨piReindex X e⟩

/-! ### Tensor products -/

theorem tensor_comm : (X.tensor Y).Iso (Y.tensor X) :=
  ⟨Representation.TensorProduct.comm X.ρ Y.ρ⟩

theorem tensor_assoc : ((X.tensor Y).tensor Z).Iso (X.tensor (Y.tensor Z)) :=
  ⟨Representation.TensorProduct.assoc X.ρ Y.ρ Z.ρ⟩

theorem tensor_one : (X.tensor 1).Iso X :=
  ⟨Representation.TensorProduct.rid k X.ρ⟩

theorem one_tensor : ((1 : FRep k G).tensor X).Iso X :=
  ⟨Representation.TensorProduct.lid k X.ρ⟩

theorem tensor_zero : (X.tensor 0).Iso 0 := by simp

theorem zero_tensor : ((0 : FRep k G).tensor X).Iso 0 := by simp

open scoped TensorProduct

theorem tensor_prod : (X.tensor (Y.prod Z)).Iso ((X.tensor Y).prod (X.tensor Z)) := by
  refine ⟨Equiv.mkOf _ _ (TensorProduct.prodRight k k X Y Z) fun g => ?_⟩
  intro v
  induction v using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | tmul x yz => rfl

theorem prod_tensor : ((X.prod Y).tensor Z).Iso ((X.tensor Z).prod (Y.tensor Z)) :=
  (tensor_comm ..).trans ((tensor_prod ..).trans (.prod (tensor_comm ..) (tensor_comm ..)))

/-! ### Duals -/

def bidual : X.Equiv X.dual.dual :=
  Equiv.mkOf _ _ (Module.evalEquiv k X) fun g x =>
    LinearMap.ext fun a => by
      change X.pair a (X.ρ g x) = X.pair a (X.ρ g⁻¹⁻¹ x)
      rw [inv_inv]

@[simp] theorem bidual_apply (x : X) (a : X.dual) : X.dual.pair (X.bidual x) a = X.pair a x := rfl

theorem dual_dual : X.dual.dual.Iso X := ⟨X.bidual.symm⟩

theorem dual_zero : (0 : FRep k G).dual.Iso 0 := by simp

theorem dual_one : (1 : FRep k G).dual.Iso 1 :=
  ⟨Equiv.mkOf _ _ (LinearMap.ringLmapEquivSelf k k k) fun _ _ => rfl⟩

theorem dual_prod : (X.prod Y).dual.Iso (X.dual.prod Y.dual) := by
  symm
  refine ⟨Equiv.mkOf _ _
    (LinearMap.coprodEquiv k (R := k) (M := X) (M₂ := Y) (M₃ := k)) fun _ _ => ?_⟩
  apply LinearMap.ext
  intro v
  rfl

def dualDistrib : (X.dual.tensor Y.dual).Equiv (X.tensor Y).dual := by
  refine Equiv.mkOf _ _ (TensorProduct.dualDistribEquiv k X Y) fun g a => ?_
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | tmul a b =>
    apply LinearMap.ext
    intro v
    induction v using TensorProduct.inductionOn with
    | add v w hv hw => rw [map_add, map_add, hv, hw]
    | tmul x y => rfl

theorem dualDistrib_apply (a : X.dual) (b : Y.dual) (x : X) (y : Y) :
    (X.tensor Y).pair (X.dualDistrib Y (a ⊗ₜ[k] b)) (x ⊗ₜ[k] y) = X.pair a x * Y.pair b y :=
  mul_comm (Y.pair b y) (X.pair a x)

theorem dual_tensor : (X.tensor Y).dual.Iso (X.dual.tensor Y.dual) :=
  ⟨(X.dualDistrib Y).symm⟩

theorem dual_tensor_hom : (X.dual.tensor Y).Iso (X.linHom Y) :=
  ⟨Representation.Equiv.dualTensorHom X.ρ Y.ρ⟩

theorem Iso.linHom {X Y Z W : FRep k G} (h : X.Iso Y) (i : Z.Iso W) :
    (X.linHom Z).Iso (Y.linHom W) :=
  (dual_tensor_hom ..).symm.trans ((h.dual.tensor i).trans (dual_tensor_hom ..))

/-! ### Restriction -/

variable {I : Type*} [Group I]

theorem comp_comp (j : I →* H) : (X.comp f).comp j = X.comp (f.comp j) := rfl

theorem comp_id : X.comp (.id G) = X := rfl

theorem comp_prod : (X.prod Y).comp f = (X.comp f).prod (Y.comp f) := rfl

theorem comp_tensor : (X.tensor Y).comp f = (X.comp f).tensor (Y.comp f) := rfl

theorem comp_one : (1 : FRep k G).comp f = 1 := rfl

theorem comp_zero : (0 : FRep k G).comp f = 0 := rfl

theorem comp_pi (X : ι → FRep k G) : (pi X).comp f = pi fun i => (X i).comp f := rfl

theorem comp_twist : (X.twist χ).comp f = (X.comp f).twist (χ.comp f) := rfl

theorem comp_line : (line χ).comp f = line (χ.comp f) := rfl

theorem comp_dual : X.dual.comp f = (X.comp f).dual := by
  apply congrArg (of (k := k) (G := H) (W := Module.Dual k X))
  apply MonoidHom.ext
  intro h
  change Module.Dual.transpose (X.ρ (f h)⁻¹) = Module.Dual.transpose (X.ρ (f h⁻¹))
  rw [map_inv f]

/-! ### Twisting -/

/-- Inverse of a linear character (there is no global group instance on the Hom). -/
def invChar : G →* k where
  toFun g := χ g⁻¹
  map_one' := by simp
  map_mul' := by intro a b; rw [mul_inv_rev, map_mul, mul_comm]

@[simp] theorem invChar_mul : invChar χ * χ = 1 := by
  ext g
  change χ g⁻¹ * χ g = 1
  rw [← map_mul, inv_mul_cancel, map_one]

@[simp] theorem mul_invChar : χ * invChar χ = 1 := by rw [mul_comm, invChar_mul]

theorem twist_twist : (X.twist χ).twist ψ = X.twist (ψ * χ) := by
  apply congrArg (of (k := k) (G := G) (W := X))
  apply MonoidHom.ext
  intro g
  exact (mul_smul (ψ g) (χ g) (X.ρ g)).symm

theorem twist_one : X.twist 1 = X := by
  apply congrArg (of (k := k) (G := G) (W := X))
  apply MonoidHom.ext
  intro g
  exact one_smul k _

theorem line_one : (line (1 : G →* k)) = 1 := twist_one _

def twistEquiv : ((line χ).tensor X).Equiv (X.twist χ) := by
  refine Equiv.mkOf _ _ (TensorProduct.lid k X) fun g v => ?_
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, map_add]
  | tmul a x =>
    change ((χ g * (show k from a)) • X.ρ g x) = χ g • X.ρ g ((show k from a) • x)
    rw [mul_smul, map_smul]

theorem line_tensor : ((line χ).tensor X).Iso (X.twist χ) := ⟨X.twistEquiv χ⟩

theorem tensor_line : (X.tensor (line χ)).Iso (X.twist χ) :=
  (tensor_comm ..).trans (line_tensor ..)

theorem line_tensor_line : ((line χ).tensor (line ψ)).Iso (line (χ * ψ)) := by
  change ((line χ).tensor ((1 : FRep k G).twist ψ)).Iso ((1 : FRep k G).twist _)
  rw [← twist_twist]
  exact line_tensor ..

theorem dual_twist : (X.twist χ).dual = X.dual.twist (invChar χ) := by
  apply congrArg (of (k := k) (G := G) (W := Module.Dual k X))
  apply MonoidHom.ext
  intro g
  exact map_smul Module.Dual.transpose (χ g⁻¹) (X.ρ g⁻¹)

theorem dual_line : (line χ).dual.Iso (line (invChar χ)) := by
  unfold line
  rw [dual_twist]
  exact dual_one.twist _

@[simp] theorem twist_invChar : (X.twist χ).twist (invChar χ) = X := by
  rw [twist_twist, invChar_mul, twist_one]

end OAI.NumberTheory.Langlands.FRep
