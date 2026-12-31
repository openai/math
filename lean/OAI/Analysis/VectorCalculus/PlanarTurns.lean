module

public import OAI.Analysis.VectorCalculus.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import OAI.Analysis.VectorCalculus.CyclicSums

/-! # Axis rotations

Positive angle according to the right-hand rule. Unbundled `turn` (Rodrigues' formula),
also available as `turnL` and (with unit proof for the axis) `turnIso`.

We differentiate with respect to the angle: the trajectory of x solves
`f'(θ) = a × f(θ)`. Since the flow preserves lengths (and so solutions are unique),
this gives quick proofs both of angle-additivity and of compatibility with cross
products. See also the coordinate formulas; at the end we compute
some pullbacks under rotations with position-dependent angle.

Namespace `PotentialSynthesis` since these are particularly used for harmonic synthesis
(e.g., flows with position-dependent angle).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace VectorCalculus.ISynth

open scoped FastVector

/-- Rotation through angle θ around axis unit a. -/
def turn (a : R3) (θ : ℝ) (x : R3) : R3 :=
  Real.cos θ • x + Real.sin θ • cross a x + ((1 - Real.cos θ) * dot a x) • a

variable {a : R3}

@[simp] theorem turn_angle_zero (a x : R3) : turn a 0 x = x := by
  simp [turn]

/-- Continuous linear map with unbundled formula `turn`. -/
def turnL (a : R3) (θ : ℝ) : R3 →L[ℝ] R3 :=
  Real.cos θ • .id ℝ R3 + Real.sin θ • crossCLM ℝ a +
    (((1 - Real.cos θ) • dotCLM ℝ a).smulRight a)

@[simp] theorem turnL_apply (a : R3) (θ : ℝ) (x : R3) :
    turnL a θ x = turn a θ x := rfl

theorem hasDerivAt_turn (ha : ‖a‖ = 1) (θ : ℝ) (x : R3) :
    HasDerivAt (fun t => turn a t x) (cross a (turn a θ x)) θ := by
  simp only [turn, cross_add_right, cross_smul_right, cross_cross_right, dot_self, ha]
  have h₁ := (Real.hasDerivAt_cos θ).smul_const x
  have h₂ := (Real.hasDerivAt_sin θ).smul_const (cross a x)
  have h₃ := (((Real.hasDerivAt_cos θ).const_sub 1).mul_const (dot a x)).smul_const a
  apply ((h₁.add h₂).add h₃).congr_deriv
  rw [cross_self_eq_zero]
  module

private theorem constant_norm {f : ℝ → R3}
    (df : ∀ t, HasDerivAt f (cross a (f t)) t) (t : ℝ) :
    ‖f t‖ = ‖f 0‖ := by
  have d (s) : HasDerivAt (fun t => dot (f t) (f t)) 0 s := by
    apply (ContinuousLinearMap.hasDerivAt_of_bilinear (B := dotCLM ℝ)
      (fun _ => df s) (fun _ => df s)).congr_deriv
    simp only [dotCLM_apply]
    rw [dot_comm (cross _ _), dot_cross_self_right, add_zero]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← dot_self, ← dot_self]
  exact is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0

private theorem unique_rotation {f g : ℝ → R3}
    (df : ∀ t, HasDerivAt f (cross a (f t)) t)
    (dg : ∀ t, HasDerivAt g (cross a (g t)) t)
    (h : f 0 = g 0) (t : ℝ) : f t = g t := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have d (s) : HasDerivAt (fun s => f s - g s) (cross a (f s - g s)) s := by
    rw [cross_sub_right]
    exact (df s).sub (dg s)
  rw [constant_norm d t, h, sub_self, norm_zero]

theorem norm_turn (ha : ‖a‖ = 1) (θ : ℝ) (x : R3) : ‖turn a θ x‖ = ‖x‖ := by
  rw [constant_norm (fun t => hasDerivAt_turn ha t x) θ, turn_angle_zero]

theorem dot_axis_turn (ha : ‖a‖ = 1) (θ : ℝ) (x : R3) :
    dot a (turn a θ x) = dot a x := by
  simp only [turn, dot_add_right, dot_smul_right, dot_self, ha]
  rw [dot_cross_self_left]
  ring

theorem turn_turn (ha : ‖a‖ = 1) (θ φ : ℝ) (x : R3) :
    turn a θ (turn a φ x) = turn a (θ + φ) x := by
  refine unique_rotation (g := fun t => turn a (t + φ) x)
    (fun t => hasDerivAt_turn ha t _) ?_ ?_ θ
  · intro t
    exact (hasDerivAt_turn ha (t + φ) x).comp_add_const t φ
  · simp

theorem turn_cross (ha : ‖a‖ = 1) (θ : ℝ) (x y : R3) :
    turn a θ (cross x y) = cross (turn a θ x) (turn a θ y) := by
  refine unique_rotation (g := fun t => cross (turn a t x) (turn a t y))
    (fun t => hasDerivAt_turn ha t _) ?_ ?_ θ
  · intro t
    apply (ContinuousLinearMap.hasDerivAt_of_bilinear (B := crossCLM ℝ)
      (fun _ => hasDerivAt_turn ha t x) (fun _ => hasDerivAt_turn ha t y)).congr_deriv
    simp only [crossCLM_apply, cross_cross_left, cross_cross_right]
    rw [dot_comm (turn a t x) a]
    abel
  · simp

theorem turn_smul (a : R3) (θ c : ℝ) (x : R3) :
    turn a θ (c • x) = c • turn a θ x :=
  map_smul (turnL a θ) c x

theorem dist_turn_le (ha : ‖a‖ = 1) (θ φ : ℝ) (x : R3) :
    dist (turn a θ x) (turn a φ x) ≤ ‖x‖ * |θ - φ| := by
  rw [dist_eq_norm]
  apply convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hasDerivAt_turn ha t x).differentiableAt) _ (Set.mem_univ φ) (Set.mem_univ θ)
  intro t _
  rw [(hasDerivAt_turn ha t x).deriv]
  apply (norm_cross_le _ _).trans
  rw [norm_turn ha, ha, one_mul]

/-! ## As an isometry -/

/-- The rotation as a linear isometry. -/
def turnIso (ha : ‖a‖ = 1) (θ : ℝ) : R3 ≃ₗᵢ[ℝ] R3 where
  toLinearMap := (turnL a θ).toLinearMap
  invFun x := turn a (-θ) x
  left_inv x := by
    change turn a (-θ) (turn a θ x) = x
    rw [turn_turn ha, neg_add_cancel, turn_angle_zero]
  right_inv x := by
    change turn a θ (turn a (-θ) x) = x
    rw [turn_turn ha, add_neg_cancel, turn_angle_zero]
  norm_map' := norm_turn ha θ

@[simp] theorem turnIso_apply (ha : ‖a‖ = 1) (θ : ℝ) (x : R3) :
    turnIso ha θ x = turn a θ x := rfl

@[simp] theorem turnIso_symm_apply (ha : ‖a‖ = 1) (θ : ℝ) (x : R3) :
    (turnIso ha θ).symm x = turn a (-θ) x := rfl

theorem dist_turn (ha : ‖a‖ = 1) (θ : ℝ) (x y : R3) :
    dist (turn a θ x) (turn a θ y) = dist x y :=
  (turnIso ha θ).dist_map x y

theorem turnIso_det (ha : ‖a‖ = 1) (θ : ℝ) :
    (turnIso ha θ).toLinearMap.det = 1 := by
  -- A square root is the rotation by half the angle; its determinant is ±1.
  let b := stdOrthonormalBasis ℝ R3
  let L := turnIso ha (θ / 2)
  have hb : ⇑(b.map L) = L.toLinearMap ∘ b.toBasis := by
    funext i
    simp
  have h := b.det_to_matrix_orthonormalBasis_real (b.map L)
  rw [hb, b.toBasis.det_comp, b.toBasis.det_self, mul_one] at h
  have he : (turnIso ha θ).toLinearMap = L.toLinearMap ∘ₗ L.toLinearMap := by
    apply LinearMap.ext
    intro x
    change turn a θ x = turn a _ (turn a _ x)
    rw [turn_turn ha, add_halves]
  rw [he, LinearMap.det_comp]
  rcases h with h | h <;> simp [h]

/-! ## Around coordinate axes -/

open Real

theorem turn_z (θ : ℝ) (x : R3) :
    turn (unitVec 2) θ x = !₂[
      cos θ * x 0 - sin θ * x 1,
      sin θ * x 0 + cos θ * x 1,
      x 2] := by
  ext i
  simp [turn, cross]
  fin_cases i <;> simp [sub_mul] <;> abel

theorem turn_y (θ : ℝ) (x : R3) :
    turn (unitVec 1) θ x = !₂[
      sin θ * x 2 + cos θ * x 0,
      x 1,
      cos θ * x 2 - sin θ * x 0] := by
  ext i
  simp [turn, cross]
  fin_cases i <;> simp [sub_mul] <;> abel

theorem turn_x (θ : ℝ) (x : R3) :
    turn (unitVec 0) θ x = !₂[
      x 0,
      cos θ * x 1 - sin θ * x 2,
      sin θ * x 1 + cos θ * x 2] := by
  ext i
  simp [turn, cross]
  fin_cases i <;> simp [sub_mul] <;> abel

/-! ## Variable angle -/

/-- Turn through angle t times a function of position. See `spin_ode` for the resulting
flow in case the function is invariant under rotation. -/
def spin (a : R3) (f : R3 → ℝ) (t : ℝ) (x : R3) : R3 :=
  turn a (t * f x) x

variable (a) (f : R3 → ℝ)

@[simp] theorem spin_zero : spin a f 0 = id := by
  funext x
  rw [spin, zero_mul, turn_angle_zero, id_eq]

variable {a}

theorem norm_spin (ha : ‖a‖ = 1) (t : ℝ) (x : R3) :
    ‖spin a f t x‖ = ‖x‖ :=
  norm_turn ha _ _

theorem dot_axis_spin (ha : ‖a‖ = 1) (t : ℝ) (x : R3) :
    dot a (spin a f t x) = dot a x :=
  dot_axis_turn ha _ _

theorem spin_ode (ha : ‖a‖ = 1)
    (hinv : ∀ θ x, f (turn a θ x) = f x) (t : ℝ) (x : R3) :
    HasDerivAt (fun t => spin a f t x)
      (f (spin a f t x) • cross a (spin a f t x)) t := by
  simp only [spin, hinv]
  have ht := (hasDerivAt_id' t).mul_const (f x)
  rw [one_mul] at ht
  exact (hasDerivAt_turn ha _ x).scomp t ht

open Topology Filter

/-- For a vector tangent to the level set of the rotation angle,
the differential acts by rigid rotation (no shear term). -/
private theorem spin_tangent {y v : R3} (c : ℝ → R3) {k : ℝ}
    (h : Differentiable ℝ (spin a f (-1)))
    (hc : HasDerivAt c v 0) (hy : c 0 = y)
    (hf : ∀ᶠ t in 𝓝 (0 : ℝ), f (c t) = k) :
    fderiv ℝ (spin a f (-1)) y v = turn a (-k) v := by
  subst y
  apply ((h (c 0)).hasFDerivAt.comp_hasDerivAt 0 hc).unique
  apply ((turnL a (-k)).hasFDerivAt.comp_hasDerivAt 0 hc).congr_of_eventuallyEq
  filter_upwards [hf] with t ht
  rw [Function.comp_apply, spin, ht, neg_one_mul]
  rfl

/-- Radial angle: pulling back a rotation rotates its axis on each sphere. -/
theorem spin_pull_cross (ha : ‖a‖ = 1) {b : R3} (hb : ‖b‖ = 1)
    (h : Differentiable ℝ (spin a f (-1)))
    (hrad : ∀ y x, ‖y‖ = ‖x‖ → f y = f x) (x : R3) :
    fderiv ℝ (spin a f (-1)) (spin a f 1 x) (cross b (spin a f 1 x)) =
      cross (turn a (-f x) b) x := by
  let y := spin a f 1 x
  have hc : HasDerivAt (fun t => turn b t y) (cross b y) 0 := by
    simpa using hasDerivAt_turn hb 0 y
  have he := spin_tangent f _ h hc (turn_angle_zero _ _)
    (Eventually.of_forall fun t => hrad _ x ((norm_turn hb t y).trans (norm_spin f ha _ _)))
  have hy : turn a (-f x) y = x := by
    unfold y spin
    rw [one_mul, turn_turn ha, neg_add_cancel, turn_angle_zero]
  rwa [turn_cross ha, hy] at he

/-- Axial angle: pulling back a transverse translation produces a plane wave,
on the region where the angle is linear. -/
theorem spin_pull_translation (ha : ‖a‖ = 1) {b : R3} (hb : dot a b = 0)
    (h : Differentiable ℝ (spin a f (-1)))
    {r k : ℝ} (hlin : ∀ y, ‖y‖ < r → f y = k * dot a y)
    {x : R3} (hx : ‖x‖ < r) :
    fderiv ℝ (spin a f (-1)) (spin a f 1 x) b =
      turn a (-(k * dot a x)) b := by
  let c (t : ℝ) := spin a f 1 x + t • b
  have hc : HasDerivAt c b 0 := by
    apply (((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add _).congr_deriv
    rw [one_smul]
  have hc0 : c 0 = spin a f 1 x := by simp [c]
  apply spin_tangent f c h hc hc0
  have hlt : ‖c 0‖ < r := by rwa [hc0, norm_spin f ha]
  filter_upwards [hc.continuousAt.norm.eventually (gt_mem_nhds hlt)] with t ht
  rw [hlin (c t) ht]
  unfold c
  rw [dot_add_right, dot_smul_right, hb, mul_zero, add_zero, dot_axis_spin f ha]

end VectorCalculus.ISynth

/-! ## Rotations in turns -/

namespace VectorCalculus.Coil

open Real
open scoped FastVector

/-- Rotation (angle in turns) around the first axis. -/
def spin (z : ℝ) : R3 ≃ₗᵢ[ℝ] R3 := ISynth.turnIso (a := unitVec 0) (by simp) (2 * π * z)

theorem spin_apply (z : ℝ) (x : R3) :
    spin z x = !₂[x 0, cos (2 * π * z) * x 1 - sin (2 * π * z) * x 2,
      sin (2 * π * z) * x 1 + cos (2 * π * z) * x 2] :=
  ISynth.turn_x ..

theorem spin_zero : spin 0 = .refl ℝ R3 :=
  LinearIsometryEquiv.ext fun _ => by simp [spin]

theorem spin_add (z w : ℝ) (x : R3) : spin (z + w) x = spin z (spin w x) := by
  simp [spin, mul_add]
  exact (ISynth.turn_turn (by simp) ..).symm

theorem spin_neg (z : ℝ) : spin (-z) = (spin z).symm :=
  LinearIsometryEquiv.ext fun _ => by simp [spin]

theorem det_spin (z : ℝ) :
    (spin z).toLinearIsometry.toContinuousLinearMap.det = 1 :=
  ISynth.turnIso_det (by simp) _

/-- Rotation around axis 2 by the same number of turns. -/
def spinZ (z : ℝ) := (cyc3.symm.trans (spin z)).trans cyc3

theorem spinZ_cyc (z : ℝ) (x : R3) : spinZ z (cyc3 x) = cyc3 (spin z x) := by simp [spinZ]

theorem spinZ_apply (z : ℝ) (x : R3) :
    spinZ z x = !₂[cos (2 * π * z) * x 0 - sin (2 * π * z) * x 1,
      sin (2 * π * z) * x 0 + cos (2 * π * z) * x 1, x 2] := by
  ext i; fin_cases i <;> simp [spinZ, spin_apply]

theorem spinZ_add (z w : ℝ) (x : R3) : spinZ (z + w) x = spinZ z (spinZ w x) := by
  simp [spinZ, spin_add]

theorem spinZ_zero : spinZ 0 = .refl ℝ R3 :=
  LinearIsometryEquiv.ext fun _ => by simp [spinZ, spin_zero]

theorem spinZ_neg (z : ℝ) : spinZ (-z) = (spinZ z).symm :=
  LinearIsometryEquiv.ext fun _ => by simp [spinZ, spin_neg]

theorem det_spinZ (z : ℝ) : (spinZ z).toLinearMap.det = 1 := by
  exact (LinearMap.det_conj (spin z).toLinearMap cyc3.toLinearEquiv).trans (det_spin z)

end VectorCalculus.Coil

end

end OAI.Analysis
