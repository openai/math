module

public import OAI.NumberTheory.Langlands.PTensor.Map
public import OAI.Analysis.Langlands.Square
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Symmetric projective tensor square

For a real or complex seminormed space `E`, `PSquare 𝕜 E` corepresents continuous
symmetric pairings out of `E` into Banach spaces. Realized inside the projective
tensor square as the range of a canonical norm-decreasing projection
(average of identity and transpose). Its norm on the algebraic symmetric
square is by definition the restriction of the projective tensor norm, not
the infimum norm using decompositions into squares (though in Hilbert space
these agree).

API parallels that of `Square` (`mul`, `sq`, `lift`, `incl`, `symm`, `map`,
`ext`, `induction_on`). `Square.mapP` for the natural map
`Square 𝕜 E →ₗ[𝕜] PSquare 𝕜 F` given a linear map `E →ₗ[𝕜] F`.
-/

public section
noncomputable section

namespace OAI.Analysis.Langlands

open NumberTheory.Langlands

open scoped PTensor

variable (𝕜 E : Type*) [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

private def delta : E ⊗π[𝕜] E →L[𝕜] E ⊗π[𝕜] E :=
  (PTensor.comm 𝕜 E E).toLinearIsometry.toContinuousLinearMap - 1

/-- The completed symmetric tensor square with projective norm. -/
def PSquare : Type _ := (delta 𝕜 E).ker

namespace PSquare

@[no_expose] instance : NormedAddCommGroup (PSquare 𝕜 E) := by unfold PSquare; infer_instance

@[no_expose] instance : NormedSpace 𝕜 (PSquare 𝕜 E) :=
  inferInstanceAs (NormedSpace 𝕜 (delta 𝕜 E).ker)

instance : CompleteSpace (PSquare 𝕜 E) :=
  (delta 𝕜 E).isClosed_ker.completeSpace_coe

instance : NormedSpace ℚ (PSquare 𝕜 E) :=
  NormedSpace.restrictScalars ℚ 𝕜 (PSquare 𝕜 E)

variable {𝕜 E}

private theorem mem_ker {x : E ⊗π[𝕜] E} :
    x ∈ (delta 𝕜 E).ker ↔ PTensor.comm 𝕜 E E x = x :=
  sub_eq_zero

/-- Isometric inclusion into the projective tensor square. -/
def incl : PSquare 𝕜 E →L[𝕜] E ⊗π[𝕜] E := (delta 𝕜 E).ker.subtypeL

@[simp]
theorem comm_incl (x : PSquare 𝕜 E) :
    PTensor.comm 𝕜 E E (incl x) = incl x := mem_ker.mp x.2

theorem incl_injective : Function.Injective (incl (𝕜 := 𝕜) (E := E)) :=
  Subtype.val_injective

@[simp]
theorem norm_incl (x : PSquare 𝕜 E) : ‖incl x‖ = ‖x‖ := by rfl

/-- Symmetrization in the completed tensor square. -/
def symm : E ⊗π[𝕜] E →L[𝕜] PSquare 𝕜 E :=
  ((2 : 𝕜)⁻¹ • (1 + (PTensor.comm 𝕜 E E).toLinearIsometry.toContinuousLinearMap)).codRestrict
    (delta 𝕜 E).ker fun x => mem_ker.mpr (by simp [add_comm])

theorem incl_symm (t : E ⊗π[𝕜] E) :
    incl (symm t) = (2 : 𝕜)⁻¹ • (t + PTensor.comm 𝕜 E E t) := by rfl

@[simp]
theorem symm_incl (x : PSquare 𝕜 E) : symm (incl x) = x := by
  apply incl_injective
  rw [incl_symm, comm_incl, ← two_smul 𝕜, inv_smul_smul₀ two_ne_zero]

@[simp]
theorem symm_comm (t : E ⊗π[𝕜] E) :
    symm (PTensor.comm 𝕜 E E t) = symm t := by
  apply incl_injective
  simp [incl_symm, add_comm]

variable (𝕜)

/-- Universal continuous symmetric bilinear map. -/
def mul : E →L[𝕜] E →L[𝕜] PSquare 𝕜 E :=
  PTensor.curry symm

/-- Canonical square tensor. -/
@[expose] def sq (x : E) : PSquare 𝕜 E := mul 𝕜 x x

theorem sq_def (x : E) : sq 𝕜 x = mul 𝕜 x x := by rfl

@[continuity, fun_prop]
theorem continuous_sq : Continuous (sq 𝕜 : E → _) :=
  (mul 𝕜).continuous.clm_apply continuous_id

@[simp]
theorem sq_zero : sq 𝕜 (0 : E) = 0 := map_zero _

theorem sq_smul (a : 𝕜) (x : E) : sq 𝕜 (a • x) = a ^ 2 • sq 𝕜 x := by
  rw [sq_def, sq_def, map_smul, map_smul, smul_apply, pow_two, smul_smul]

@[simp]
theorem symm_tmul (x y : E) : symm (x ⊗πₜ[𝕜] y) = mul 𝕜 x y := by simp [mul]

theorem mul_comm (x y : E) : mul 𝕜 x y = mul 𝕜 y x := by
  simpa using symm_comm (y ⊗πₜ[𝕜] x)

theorem incl_mul (x y : E) :
    incl (mul 𝕜 x y) = (2 : 𝕜)⁻¹ • (x ⊗πₜ[𝕜] y + y ⊗πₜ[𝕜] x) := by
  rw [← symm_tmul, incl_symm, PTensor.comm_tmul]

@[simp]
theorem incl_sq (x : E) :
    incl (sq 𝕜 x) = x ⊗πₜ[𝕜] x := by
  rw [sq_def, incl_mul, ← two_smul 𝕜, inv_smul_smul₀ two_ne_zero]

theorem sq_add (x y : E) :
    sq 𝕜 (x + y) = sq 𝕜 x + (2 : 𝕜) • mul 𝕜 x y + sq 𝕜 y := by
  simp only [sq_def, map_add, add_apply, mul_comm 𝕜 y x, two_smul, add_assoc]

theorem sq_sub_sq (x y : E) : sq 𝕜 x - sq 𝕜 y = mul 𝕜 (x - y) (x + y) := by
  rw [sq_def, sq_def, map_sub, sub_apply, map_add, map_add, mul_comm 𝕜 y x]
  exact (add_sub_add_right_eq_sub ..).symm.trans (by rw [add_comm (mul 𝕜 y y)])

variable {𝕜}

theorem norm_symm_le (x : E ⊗π[𝕜] E) : ‖symm x‖ ≤ ‖x‖ := by
  rw [← norm_incl, incl_symm, norm_smul, norm_inv, RCLike.norm_ofNat]
  apply (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 2)).mpr
  exact (norm_add_le ..).trans_eq (by simp [two_mul])

variable (𝕜) in
theorem norm_mul_le (x y : E) : ‖mul 𝕜 x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [← symm_tmul]
  exact (norm_symm_le _).trans (PTensor.norm_tmul_le ..)

variable (𝕜) in
theorem norm_sq_le (x : E) : ‖sq 𝕜 x‖ ≤ ‖x‖ ^ 2 :=
  (norm_mul_le ..).trans_eq (pow_two _).symm

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

section

variable [CompleteSpace F]

/-- Extend the symmetric part of a bilinear map. -/
def lift (f : E →L[𝕜] E →L[𝕜] F) : PSquare 𝕜 E →L[𝕜] F :=
  PTensor.lift f ∘L incl

theorem lift_mul' (f : E →L[𝕜] E →L[𝕜] F) (x y : E) :
    lift f (mul 𝕜 x y) = (2 : 𝕜)⁻¹ • (f x y + f y x) := by
  simp only [lift, ContinuousLinearMap.comp_apply, incl_mul, map_smul, map_add,
    PTensor.lift_tmul]

theorem lift_mul (f : E →L[𝕜] E →L[𝕜] F) (hf : ∀ x y, f x y = f y x) (x y : E) :
    lift f (mul 𝕜 x y) = f x y := by
  rw [lift_mul', hf y x, ← two_smul 𝕜, inv_smul_smul₀ two_ne_zero]

@[simp]
theorem lift_sq (f : E →L[𝕜] E →L[𝕜] F) (x : E) : lift f (sq 𝕜 x) = f x x := by
  simp [lift]

theorem norm_lift_le (f : E →L[𝕜] E →L[𝕜] F) : ‖lift f‖ ≤ ‖f‖ :=
  (lift f).opNorm_le_bound (norm_nonneg f) fun x =>
    ((PTensor.lift f).le_opNorm (incl x)).trans_eq (by rw [PTensor.norm_lift, norm_incl])

end

@[elab_as_elim, induction_eliminator]
protected theorem induction_on {motive : PSquare 𝕜 E → Prop} (x : PSquare 𝕜 E)
    (closed : IsClosed {x | motive x})
    (mul : ∀ x y, motive (mul 𝕜 x y))
    (add : ∀ a b, motive a → motive b → motive (a + b)) : motive x := by
  rw [← symm_incl x]
  induction incl x with
  | closed => exact closed.preimage symm.continuous
  | tmul x y => rw [symm_tmul]; exact mul x y
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb

theorem ext {f g : PSquare 𝕜 E →L[𝕜] F} (h : ∀ x y, f (mul 𝕜 x y) = g (mul 𝕜 x y)) :
    f = g := by
  refine ContinuousLinearMap.ext fun x => ?_
  induction x with
  | closed => exact isClosed_eq f.continuous g.continuous
  | mul x y => exact h x y
  | add _ _ ha hb => rw [map_add, map_add, ha, hb]

theorem ext_sq {f g : PSquare 𝕜 E →L[𝕜] F} (h : ∀ x, f (sq 𝕜 x) = g (sq 𝕜 x)) : f = g := by
  refine ext fun x y => ?_
  have hh := h (x + y)
  rw [sq_add, map_add, map_add, map_add, map_add, map_smul, map_smul, h x, h y] at hh
  have hs := add_left_cancel (add_right_cancel hh)
  rw [← inv_smul_smul₀ (two_ne_zero (α := 𝕜)) (f _), hs, inv_smul_smul₀ two_ne_zero]

end

variable {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Pushforward on completed symmetric squares. -/
def map (f : E →L[𝕜] F) : PSquare 𝕜 E →L[𝕜] PSquare 𝕜 F :=
  ((PTensor.map f f).comp incl).codRestrict (delta 𝕜 F).ker fun x => by
    rw [mem_ker, ContinuousLinearMap.comp_apply, PTensor.comm_map, comm_incl]

theorem incl_map (f : E →L[𝕜] F) (x : PSquare 𝕜 E) :
    incl (map f x) = PTensor.map f f (incl x) := by rfl

@[simp]
theorem map_mul (f : E →L[𝕜] F) (x y : E) :
    map f (mul 𝕜 x y) = mul 𝕜 (f x) (f y) := by
  apply incl_injective
  rw [incl_map, incl_mul, incl_mul, map_smul, map_add, PTensor.map_tmul, PTensor.map_tmul]

theorem norm_map_le (f : E →L[𝕜] F) : ‖map f‖ ≤ ‖f‖ ^ 2 := by
  rw [pow_two]
  apply le_trans _ (PTensor.norm_map_le f f)
  refine (map f).opNorm_le_bound (norm_nonneg (PTensor.map f f)) fun x => ?_
  rw [← norm_incl, incl_map, ← norm_incl x]
  exact (PTensor.map f f).le_opNorm _

@[simp]
theorem map_sq (f : E →L[𝕜] F) (x : E) : map f (sq 𝕜 x) = sq 𝕜 (f x) :=
  map_mul ..

@[simp]
theorem map_id : map (ContinuousLinearMap.id 𝕜 _ : E →L[𝕜] E) = ContinuousLinearMap.id 𝕜 _ :=
  ext fun x y => map_mul _ x y

theorem map_comp {G : Type*} [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (g : F →L[𝕜] G) (f : E →L[𝕜] F) : map (g ∘L f) = map g ∘L map f :=
  ext fun _ _ => by simp only [map_mul, ContinuousLinearMap.comp_apply]

end PSquare

namespace Square

variable {𝕜 E}
variable {A : Type*} [AddCommGroup A]

section

variable [Module 𝕜 A]

/-- Natural map of algebraic to completed symmetric square along a linear map. -/
def mapP (f : A →ₗ[𝕜] E) : Square 𝕜 A →ₗ[𝕜] PSquare 𝕜 E :=
  lift <| LinearMap.mk₂ 𝕜 (fun x y => PSquare.mul 𝕜 (f x) (f y))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

@[simp]
theorem mapP_mul (f : A →ₗ[𝕜] E) (x y : A) :
    mapP f (mul 𝕜 x y) = PSquare.mul 𝕜 (f x) (f y) := by
  rw [mapP, lift_mul]
  · rfl
  · exact fun x y => PSquare.mul_comm 𝕜 (f x) (f y)

@[simp]
theorem mapP_sq (f : A →ₗ[𝕜] E) (x : A) : mapP f (sq 𝕜 x) = PSquare.sq 𝕜 (f x) :=
  mapP_mul ..

end

variable (𝕜) [Module ℚ A]

private def ratMk (f : A →+ E) : A →ₗ[ℚ] A →ₗ[ℚ] PSquare 𝕜 E := by
  letI := NormedSpace.restrictScalars ℚ 𝕜 E
  refine LinearMap.mk₂ ℚ (fun x y => PSquare.mul 𝕜 (f x) (f y))
    (by intros; simp) ?_ (by intros; simp) ?_
  · intro c x y
    rw [PSquare.mul_comm, map_rat_smul, map_rat_smul, PSquare.mul_comm]
  · intro c x y
    rw [map_rat_smul, map_rat_smul]

/-- Variant where the source is over ℚ. -/
def mapP_rat (f : A →+ E) : Square ℚ A →ₗ[ℚ] PSquare 𝕜 E :=
  lift (ratMk 𝕜 f)

@[simp]
theorem mapP_rat_mul (f : A →+ E) (x y : A) :
    mapP_rat 𝕜 f (mul ℚ x y) = PSquare.mul 𝕜 (f x) (f y) :=
  lift_mul (ratMk 𝕜 f) (fun x y => PSquare.mul_comm 𝕜 (f x) (f y)) x y

@[simp]
theorem mapP_rat_sq (f : A →+ E) (x : A) : mapP_rat 𝕜 f (sq ℚ x) = PSquare.sq 𝕜 (f x) :=
  mapP_rat_mul ..

end Square

theorem Square.denseRange_mapP :
    DenseRange (Square.mapP (LinearMap.id : E →ₗ[𝕜] E)) := by
  intro x
  induction x with
  | closed => exact isClosed_closure
  | mul x y =>
    exact subset_closure ⟨Square.mul 𝕜 x y, Square.mapP_mul _ x y⟩
  | add a b ha hb =>
    exact (Square.mapP (LinearMap.id : E →ₗ[𝕜] E)).range.topologicalClosure.add_mem ha hb

end OAI.Analysis.Langlands
