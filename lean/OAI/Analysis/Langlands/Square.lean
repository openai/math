module

public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Symmetric square

For a vector space `E` over a characteristic not two field `𝕜`, the symmetric square
`Square 𝕜 E` corepresents symmetric pairings; realized inside the tensor square
as the image of the averaging idempotent for transposition. Companion `PSquare`
for projective norms.

API:
* `Square.mul 𝕜` universal symmetric bilinear pairing; `Square.sq 𝕜` its diagonal
* `Square.lift f` extension from the symmetric part of a bilinear pairing
* `Square.ext`, `Square.induction_on` reduction to products
* `Square.map` induced by a linear map
* `Square.incl` inclusion into the tensor square; `Square.symm` symmetrization
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Langlands

open scoped TensorProduct

variable (𝕜 E : Type*) [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Flip-symmetric tensors as submodule. -/
def Square.space : Submodule 𝕜 (E ⊗[𝕜] E) :=
  LinearMap.ker ((TensorProduct.comm 𝕜 E E).toLinearMap - LinearMap.id)

/-- The symmetric square. -/
def Square [NeZero (2 : 𝕜)] : Type _ := Square.space 𝕜 E

namespace Square

variable [NeZero (2 : 𝕜)]

instance : AddCommGroup (Square 𝕜 E) := by unfold Square; infer_instance
instance : Module 𝕜 (Square 𝕜 E) := (space 𝕜 E).module

variable {𝕜 E}
variable {F : Type*} [AddCommGroup F] [Module 𝕜 F]

omit [NeZero (2 : 𝕜)] in
theorem mem_space {x : E ⊗[𝕜] E} :
    x ∈ space 𝕜 E ↔ TensorProduct.comm 𝕜 E E x = x :=
  LinearMap.mem_ker.trans sub_eq_zero

/-- Inclusion into the tensor square. -/
def incl : Square 𝕜 E →ₗ[𝕜] E ⊗[𝕜] E := (space 𝕜 E).subtype

@[simp]
theorem comm_incl (x : Square 𝕜 E) :
    TensorProduct.comm 𝕜 E E (incl x) = incl x := mem_space.mp x.2

theorem incl_injective : Function.Injective (incl (𝕜 := 𝕜) (E := E)) :=
  Subtype.val_injective

/-- Symmetrize a tensor. -/
def symm : E ⊗[𝕜] E →ₗ[𝕜] Square 𝕜 E :=
  ((2 : 𝕜)⁻¹ • (LinearMap.id + (TensorProduct.comm 𝕜 E E).toLinearMap)).codRestrict
    (space 𝕜 E) fun x => by simp [mem_space, add_comm]

theorem incl_symm (t : E ⊗[𝕜] E) :
    incl (symm t) = (2 : 𝕜)⁻¹ • (t + TensorProduct.comm 𝕜 E E t) := rfl

@[simp]
theorem symm_incl (x : Square 𝕜 E) : symm (incl x) = x := by
  apply incl_injective
  rw [incl_symm, comm_incl, ← two_smul 𝕜, inv_smul_smul₀ two_ne_zero]

@[simp]
theorem symm_comm (t : E ⊗[𝕜] E) :
    symm (TensorProduct.comm 𝕜 E E t) = symm t := by
  apply incl_injective
  simp [incl_symm, add_comm]

variable (𝕜)

/-- Universal symmetric bilinear map. -/
def mul : E →ₗ[𝕜] E →ₗ[𝕜] Square 𝕜 E :=
  (TensorProduct.mk 𝕜 E E).compr₂ symm

/-- Canonical square tensor. -/
def sq (x : E) : Square 𝕜 E := mul 𝕜 x x

theorem sq_def (x : E) : sq 𝕜 x = mul 𝕜 x x := rfl

@[simp]
theorem sq_zero : sq 𝕜 (0 : E) = 0 := map_zero _

theorem sq_smul (a : 𝕜) (x : E) : sq 𝕜 (a • x) = a ^ 2 • sq 𝕜 x := by
  rw [sq_def, sq_def, map_smul, map_smul, LinearMap.smul_apply, pow_two, smul_smul]

@[simp]
theorem symm_tmul (x y : E) : symm (x ⊗ₜ[𝕜] y) = mul 𝕜 x y := rfl

theorem mul_comm (x y : E) : mul 𝕜 x y = mul 𝕜 y x := by
  simpa using symm_comm (y ⊗ₜ[𝕜] x)

theorem incl_mul (x y : E) :
    incl (mul 𝕜 x y) = (2 : 𝕜)⁻¹ • (x ⊗ₜ[𝕜] y + y ⊗ₜ[𝕜] x) :=
  incl_symm (x ⊗ₜ[𝕜] y)

@[simp]
theorem incl_sq (x : E) :
    incl (sq 𝕜 x) = x ⊗ₜ[𝕜] x := by
  rw [sq_def, incl_mul, ← two_smul 𝕜, inv_smul_smul₀ two_ne_zero]

theorem sq_add (x y : E) :
    sq 𝕜 (x + y) = sq 𝕜 x + (2 : 𝕜) • mul 𝕜 x y + sq 𝕜 y := by
  simp only [sq_def, map_add, LinearMap.add_apply, mul_comm 𝕜 y x, two_smul, add_assoc]

theorem sq_sub_sq (x y : E) : sq 𝕜 x - sq 𝕜 y = mul 𝕜 (x - y) (x + y) := by
  rw [sq_def, sq_def, map_sub, LinearMap.sub_apply, map_add, map_add, mul_comm 𝕜 y x]
  exact (add_sub_add_right_eq_sub ..).symm.trans (by rw [add_comm (mul 𝕜 y y)])

variable {𝕜}

/-- Extend the symmetric part of a bilinear map. -/
def lift (f : E →ₗ[𝕜] E →ₗ[𝕜] F) : Square 𝕜 E →ₗ[𝕜] F :=
  TensorProduct.lift f ∘ₗ incl

theorem lift_mul' (f : E →ₗ[𝕜] E →ₗ[𝕜] F) (x y : E) :
    lift f (mul 𝕜 x y) = (2 : 𝕜)⁻¹ • (f x y + f y x) := by
  simp only [lift, LinearMap.comp_apply, incl_mul, map_smul, map_add,
    TensorProduct.lift.tmul]

theorem lift_mul (f : E →ₗ[𝕜] E →ₗ[𝕜] F) (hf : ∀ x y, f x y = f y x) (x y : E) :
    lift f (mul 𝕜 x y) = f x y := by
  rw [lift_mul', hf y x, ← two_smul 𝕜, inv_smul_smul₀ two_ne_zero]

@[simp]
theorem lift_sq (f : E →ₗ[𝕜] E →ₗ[𝕜] F) (x : E) : lift f (sq 𝕜 x) = f x x := by
  simp [lift]

@[elab_as_elim]
theorem induction_on {motive : Square 𝕜 E → Prop} (x : Square 𝕜 E) (zero : motive 0)
    (mul : ∀ x y, motive (mul 𝕜 x y))
    (add : ∀ a b, motive a → motive b → motive (a + b)) : motive x := by
  rw [← zero_add x]
  apply add 0 x zero
  rw [← symm_incl x]
  induction incl x with
  | tmul x y => exact mul x y
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb

theorem ext {f g : Square 𝕜 E →ₗ[𝕜] F} (h : ∀ x y, f (mul 𝕜 x y) = g (mul 𝕜 x y)) :
    f = g := by
  refine LinearMap.ext fun x => ?_
  induction x using induction_on with
  | zero => rw [map_zero, map_zero]
  | mul x y => exact h x y
  | add _ _ ha hb => rw [map_add, map_add, ha, hb]

theorem ext_sq {f g : Square 𝕜 E →ₗ[𝕜] F} (h : ∀ x, f (sq 𝕜 x) = g (sq 𝕜 x)) : f = g := by
  refine ext fun x y => ?_
  have hh := h (x + y)
  rw [sq_add, map_add, map_add, map_add, map_add, map_smul, map_smul, h x, h y] at hh
  have hs := add_left_cancel (add_right_cancel hh)
  rw [← inv_smul_smul₀ (two_ne_zero (α := 𝕜)) (f _), hs, inv_smul_smul₀ two_ne_zero]

/-- Pushforward on symmetric squares. -/
def map (f : E →ₗ[𝕜] F) : Square 𝕜 E →ₗ[𝕜] Square 𝕜 F :=
  lift (((mul 𝕜).compl₂ f).comp f)

@[simp]
theorem map_mul (f : E →ₗ[𝕜] F) (x y : E) :
    map f (mul 𝕜 x y) = mul 𝕜 (f x) (f y) := by
  exact lift_mul (((mul 𝕜).compl₂ f).comp f) (fun _ _ => mul_comm 𝕜 _ _) x y

@[simp]
theorem map_sq (f : E →ₗ[𝕜] F) (x : E) : map f (sq 𝕜 x) = sq 𝕜 (f x) :=
  map_mul ..

@[simp]
theorem map_id : map (LinearMap.id : E →ₗ[𝕜] E) = LinearMap.id :=
  ext fun x y => map_mul _ x y

theorem map_comp {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    (g : F →ₗ[𝕜] G) (f : E →ₗ[𝕜] F) : map (g ∘ₗ f) = map g ∘ₗ map f :=
  ext fun _ _ => by simp only [map_mul, LinearMap.comp_apply]

end Square

end OAI.Analysis.Langlands
