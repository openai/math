module

public import OAI.NumberTheory.Langlands.FRep.FRepOp

/-!
# Maps on sums; tensor-Hom
-/

@[expose] public section

set_option autoImplicit false

universe u

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k l : Type} {G : Type u} {H : Type*} [Field k] [Field l] [Group G] [Group H]
  (X Y Z : FRep k G)

theorem homDim_pos : 0 < X.homDim Y ↔ ∃ f : X.Hom Y, f ≠ 0 :=
  Module.finrank_pos_iff.trans (nontrivial_iff_exists_ne 0)

theorem homDim_eq_zero : X.homDim Y = 0 ↔ ∀ f : X.Hom Y, f = 0 := by
  simpa using not_congr (homDim_pos X Y)

@[simp] theorem homDim_zero_left : (0 : FRep k G).homDim X = 0 := by
  apply (homDim_eq_zero _ _).mpr
  intro f
  ext x
  rw [Subsingleton.elim x 0]
  simp

@[simp] theorem homDim_zero_right : X.homDim 0 = 0 := by
  apply (homDim_eq_zero _ _).mpr
  intro f
  ext
  exact Subsingleton.elim ..

/-! ### Binary sums -/

namespace Hom
variable {X Y Z}

def coprod (f : X.Hom Z) (g : Y.Hom Z) : (X.prod Y).Hom Z :=
  mk' _ _ (f.toLinearMap.coprod g.toLinearMap) fun h p => by
    change f (X.ρ h p.1) + g (Y.ρ h p.2) = Z.ρ h (f p.1 + g p.2)
    rw [map_add, f.comm, g.comm]

@[simp] theorem coprod_apply (f : X.Hom Z) (g : Y.Hom Z) (p) :
    f.coprod g p = f p.1 + g p.2 := rfl

def prod' (f : X.Hom Y) (g : X.Hom Z) : X.Hom (Y.prod Z) :=
  f.prod g

@[simp] theorem prod'_apply (f : X.Hom Y) (g : X.Hom Z) (x) :
    f.prod' g x = (f x, g x) := rfl

end Hom

def homProd : X.Hom (Y.prod Z) ≃ₗ[k] X.Hom Y × X.Hom Z where
  toFun f := ((Y.fst Z).comp f, (Y.snd Z).comp f)
  invFun p := p.1.prod' p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

def prodHom : (X.prod Y).Hom Z ≃ₗ[k] X.Hom Z × Y.Hom Z where
  toFun f := (f.comp (X.inl Y), f.comp (X.inr Y))
  invFun p := p.1.coprod p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext ⟨x, y⟩
    change f (x, 0) + f (0, y) = f (x, y)
    rw [← map_add f]
    congr 1
    exact Prod.ext (add_zero x) (zero_add y)
  right_inv p := by
    apply Prod.ext
    · ext x
      change p.1 x + p.2 0 = p.1 x
      rw [map_zero, add_zero]
    · ext y
      change p.1 0 + p.2 y = p.2 y
      rw [map_zero, zero_add]

@[simp] theorem homDim_prod_right :
    X.homDim (Y.prod Z) = X.homDim Y + X.homDim Z :=
  (X.homProd Y Z).finrank_eq.trans Module.finrank_prod

@[simp] theorem homDim_prod_left :
    (X.prod Y).homDim Z = X.homDim Z + Y.homDim Z :=
  (X.prodHom Y Z).finrank_eq.trans Module.finrank_prod

/-! ### Finite sums -/

variable {ι : Type}

section Finite
variable [Finite ι] (A : ι → FRep k G)

def proj (i : ι) : (pi A).Hom (A i) :=
  Hom.mk' _ _ (LinearMap.proj i) (fun _ _ => rfl)

@[simp] theorem proj_apply (i) (x) : proj A i x = x i := rfl

def single [DecidableEq ι] (i : ι) : (A i).Hom (pi A) :=
  Hom.mk' _ _ (LinearMap.single k (fun i => (A i).V) i) fun g x => by
    funext j
    rw [ρ_pi_apply]
    change Pi.single (M := fun i => (A i).V) i ((A i).ρ g x) j =
      (A j).ρ g (Pi.single (M := fun i => (A i).V) i x j)
    by_cases h : j = i
    · subst j; simp
    · simp [h]

@[simp] theorem single_apply [DecidableEq ι] (i) (x) :
    single A i x = Pi.single (M := fun i => (A i).V) i x := rfl

def homPi : X.Hom (pi A) ≃ₗ[k] (∀ i, X.Hom (A i)) where
  toFun f i := (proj A i).comp f
  invFun f := Hom.mk' _ _ (LinearMap.pi fun i => (f i).toLinearMap)
    (fun g x => funext fun i => (f i).comm g x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable {X A}

def piMk (f : ∀ i, X.Hom (A i)) : X.Hom (pi A) :=
  (X.homPi A).symm f

@[simp] theorem piMk_apply (f : ∀ i, X.Hom (A i)) (x) (i) :
    piMk f x i = f i x := rfl

variable {B : ι → FRep k G}

def piMap (f : ∀ i, (A i).Hom (B i)) : (pi A).Hom (pi B) :=
  piMk fun i => (f i).comp (proj A i)

@[simp] theorem piMap_apply (f : ∀ i, (A i).Hom (B i)) (x) (i) :
    piMap f x i = f i (x i) := rfl

end Finite

section Fintype
variable [Fintype ι] {A : ι → FRep k G} {X}

def piDesc (f : ∀ i, (A i).Hom X) : (pi A).Hom X :=
  ∑ i, (f i).comp (proj A i)

@[simp] theorem piDesc_apply (f : ∀ i, (A i).Hom X) (x) :
    piDesc f x = ∑ i, f i (x i) := by
  unfold piDesc
  rw [Representation.IntertwiningMap.sum_apply]
  rfl

theorem piDesc_single [DecidableEq ι] (f : ∀ i, (A i).Hom X) (i) (x) :
    piDesc f (single A i x) = f i x := by
  rw [piDesc_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · simp

variable (A X)

theorem sum_single [DecidableEq ι] (x : pi A) : ∑ i, single A i (x i) = x :=
  Finset.univ_sum_single x

-- Argument order X A.
def piHom [DecidableEq ι] : (pi A).Hom X ≃ₗ[k] (∀ i, (A i).Hom X) where
  toFun f i := f.comp (single A i)
  invFun := piDesc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext x
    simp only [Representation.IntertwiningMap.coe_toLinearMap]
    rw [piDesc_apply]
    change ∑ i, f (single A i (x i)) = f x
    rw [← map_sum, sum_single]
  right_inv f := by
    funext i
    ext x
    exact piDesc_single f i x

@[simp] theorem homDim_pi_right :
    X.homDim (pi A) = ∑ i, X.homDim (A i) :=
  (X.homPi A).finrank_eq.trans (Module.finrank_pi_fintype k)

@[simp] theorem homDim_pi_left :
    (pi A).homDim X = ∑ i, (A i).homDim X := by
  classical
  exact (X.piHom A).finrank_eq.trans (Module.finrank_pi_fintype k)

end Fintype

@[simp] theorem homDim_copies_left (n : ℕ) :
    (X.copies n).homDim Y = n * X.homDim Y := by simp [copies]

@[simp] theorem homDim_copies_right (n : ℕ) :
    X.homDim (Y.copies n) = n * X.homDim Y := by simp [copies]

/-! ### Tensor-Hom adjunction -/

open scoped TensorProduct

/-- Evaluation wrapper avoiding coercions. -/
abbrev linEval : (X.linHom Y) →ₗ[k] X →ₗ[k] Y := LinearMap.id

theorem linEval_ρ (f : X.linHom Y) (g : G) (x : X) :
    X.linEval Y ((X.linHom Y).ρ g f) (X.ρ g x) =
      Y.ρ g (X.linEval Y f x) := by
  change Y.ρ g (X.linEval Y f (X.ρ g⁻¹ (X.ρ g x))) = _
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  rfl

namespace Hom
variable {X Y Z}

def uncurry (f : X.Hom (Y.linHom Z)) : (X.tensor Y).Hom Z :=
  mk' _ _ (TensorProduct.lift (Y.linEval Z ∘ₗ f.toLinearMap)) fun g v => by
    induction v using TensorProduct.inductionOn with
    | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, map_add]
    | tmul x y =>
      change Y.linEval Z (f (X.ρ g x)) (Y.ρ g y) =
        Z.ρ g (Y.linEval Z (f x) y)
      rw [f.comm, linEval_ρ]

@[simp] theorem uncurry_tmul (f : X.Hom (Y.linHom Z)) (x : X) (y : Y) :
    f.uncurry (x ⊗ₜ[k] y) = Y.linEval Z (f x) y := rfl

def curry (f : (X.tensor Y).Hom Z) : X.Hom (Y.linHom Z) :=
  mk' _ _ (TensorProduct.curry f.toLinearMap) fun g x => by
    apply LinearMap.ext
    intro y
    change f ((X.ρ g x) ⊗ₜ[k] y) = Z.ρ g (f (x ⊗ₜ[k] (Y.ρ g⁻¹ y)))
    rw [← f.comm]
    congr 1
    change _ = X.ρ g x ⊗ₜ[k] (Y.ρ g (Y.ρ g⁻¹ y))
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl

@[simp] theorem linEval_curry (f : (X.tensor Y).Hom Z) (x : X) (y : Y) :
    Y.linEval Z (f.curry x) y = f (x ⊗ₜ[k] y) := rfl

end Hom

def curryEquiv : (X.tensor Y).Hom Z ≃ₗ[k] X.Hom (Y.linHom Z) where
  toFun := Hom.curry
  invFun := Hom.uncurry
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    apply DFunLike.ext
    intro v
    induction v using TensorProduct.inductionOn with
    | add v w hv hw => rw [map_add, map_add, hv, hw]
    | tmul x y => rfl
  right_inv _ := rfl

theorem homDim_curry :
    (X.tensor Y).homDim Z = X.homDim (Y.linHom Z) :=
  (X.curryEquiv Y Z).finrank_eq

theorem homDim_tensor_left :
    (X.tensor Y).homDim Z = X.homDim (Y.dual.tensor Z) :=
  (homDim_curry ..).trans ((Iso.refl _).homDim (dual_tensor_hom ..).symm)

theorem homDim_tensor_right :
    X.homDim (Y.tensor Z) = (X.tensor Y.dual).homDim Z := by
  rw [homDim_tensor_left]
  exact (Iso.refl _).homDim (Y.dual_dual.symm.tensor (.refl _))

theorem homDim_eq_invariant :
    X.homDim Y = (1 : FRep k G).homDim (X.dual.tensor Y) :=
  ((one_tensor X).symm.homDim (.refl Y)).trans (homDim_tensor_left ..)

@[simp] theorem homDim_dual : X.dual.homDim Y.dual = Y.homDim X := by
  rw [X.dual.homDim_eq_invariant, Y.homDim_eq_invariant]
  exact (Iso.refl _).homDim ((X.dual_dual.tensor (.refl _)).trans (tensor_comm ..))

@[simp] theorem homDim_twist (χ : G →* k) :
    (X.twist χ).homDim (Y.twist χ) = X.homDim Y := by
  rw [← (X.tensor_line χ).homDim (.refl _), homDim_tensor_left]
  apply (Iso.refl _).homDim
  refine ((dual_line χ).tensor (.refl _)).trans ((line_tensor ..).trans ?_)
  rw [twist_invChar]

end OAI.NumberTheory.Langlands.FRep
