module

import Mathlib.LinearAlgebra.Matrix.SchurComplement

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.KinCov
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarTile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge

/-!
# Screen screws

Local changes of clock and axial angle. These act on the screen, and
even extend unchanged over a radial collar. We record some algebra of
their Jacobians, both on and off the screen; also the extent to which
these are determined by just the value trace.

* `swing` for a general time-dependent family.
* `Screw.map` for affine families.
* `Screw.jac` at a point gives either Jacobian (via `frameAt` in
  the general case). This factors into a rotation with possible
  inversion (`moveM`) and a shear-dilation (`kick`). These factors
  both extend their screen tangent action by mapping the radial
  vector to the radial vector.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Screen.Kin

open ZoomCalc AxK StageFloor Cal Matrix Set Filter

variable [Zoom]

def swing (b : Bool) (f α : K → K) (x : KV 4) : KV 4 :=
  ktx (f (x 0)) (ksp (moveM b (α (x 0)) *ᵥ x))

namespace Rock

/-! ## Euclidean tangency on the screen -/

theorem face_zero (T n) : face T n 0 = T := rfl
theorem dr_zero (x) : dr x 0 = 0 := rfl
theorem axis_zero (x) : axis x 0 = 0 := rfl

def normal (n : KS2) : KV 4 := ktx 0 n.val

theorem normal_sq (n) : normal n ⬝ᵥ normal n = 1 := by
  rw [normal, ktx_dotProduct, n.property, mul_zero, zero_add]

theorem normal_zero (n) : normal n 0 = 0 := rfl

theorem dr_face (T n) : dr (face T n) = normal n := by
  rw [dr, srad_face, face, ksp_ktx, inv_smul_smul₀ (by norm_num)]
  rfl

theorem conormal_face (T n) : conormal (face T n) = -normal n := by
  rw [conormal, dr_face]

theorem tang_eq (n) :
    tang n = 1 - vecMulVec (normal n) (normal n) := rfl

theorem transpose_tang (n) : (tang n)ᵀ = tang n := by
  rw [tang_eq, transpose_sub, transpose_vecMulVec, transpose_one]

theorem tang_mulVec (n x) :
    tang n *ᵥ x = x - (normal n ⬝ᵥ x) • normal n := by
  rw [tang_eq, sub_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul]

theorem tang_normal (n) : tang n *ᵥ normal n = 0 := by
  rw [tang_mulVec, normal_sq, one_smul, sub_self]

theorem tang_sq (n) : tang n * tang n = tang n := by
  nth_rw 2 [tang_eq]
  rw [Matrix.mul_sub, Matrix.mul_one, mul_vecMulVec, tang_normal, zero_vecMulVec,
    sub_zero]

/-- A linear map identifies tangent projectors as soon as it identifies
ambient normals on both sides. -/
theorem tang_comm {n m} {A : KMat 4 4} (h : A *ᵥ normal n = normal m)
    (k : Aᵀ *ᵥ normal m = normal n) :
    A * tang n = tang m * A := by
  rw [tang_eq, tang_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    mul_vecMulVec, vecMulVec_mul, h, ← mulVec_transpose, k]

theorem det_one_add_vecMulVec (x y : KV 4) :
    (1 + vecMulVec x y).det = 1 + y ⬝ᵥ x := by
  have : vecMulVec x y = replicateCol Unit x * replicateRow Unit y := by
    ext; simp [mul_apply, vecMulVec_apply]
  rw [this, det_one_add_replicateCol_mul_replicateRow]

/-- Tangent determinant, with an arbitrary last column. -/
theorem tang_det (n v) : (tang n + vecMulVec v (normal n)).det = normal n ⬝ᵥ v := by
  have e : tang n + vecMulVec v (normal n) = 1 + vecMulVec (v-normal n) (normal n) := by
    rw [sub_vecMulVec, tang_eq]
    abel
  rw [e, det_one_add_vecMulVec, dotProduct_sub, normal_sq]
  abel

/-- Normal map via comparison with one canonical extension `B`. -/
theorem normal_factor {n m} {A B : KMat 4 4} (h : A * tang n = B * tang n)
    (hb : B *ᵥ normal n = normal m) (ht : Bᵀ *ᵥ normal m = normal n) :
    let f := normal m ⬝ᵥ A *ᵥ normal n
    A.det = f * B.det ∧ Aᵀ *ᵥ normal m = f • normal n := by
  have e : (tang m + vecMulVec (A *ᵥ normal n) (normal m)) * B = A := by
    rw [Matrix.add_mul, ← tang_comm hb ht, ← h, vecMulVec_mul, ← mulVec_transpose, ht,
      ← mul_vecMulVec, ← Matrix.mul_add, tang_eq, sub_add_cancel, Matrix.mul_one]
  constructor
  · conv => lhs; rw [← e, det_mul, tang_det]
  · conv =>
      lhs
      rw [← e, transpose_mul, ← mulVec_mulVec, transpose_add, transpose_tang,
        transpose_vecMulVec, add_mulVec, tang_normal, zero_add, vecMulVec_mulVec,
        op_smul_eq_smul, dotProduct_comm, mulVec_smul, ht]

/-! ## Axis and Euclidean actions -/

theorem axis_shiftT (t x) : axis (shiftT t x) = axis x := rfl
theorem axis_face (t T n) : axis (face t n) = axis (face T n) := rfl

theorem axis_rot (φ x) : axis (rot φ x) = rot φ (axis x) := by
  let s := φ.sin
  let c := φ.cos
  funext i; fin_cases i
  · rfl
  · change -(s * x 1 + c * x 2) = c * -x 2 - s * x 1
    ring
  · change c * x 1 - s * x 2 = s * -x 2 + c * x 1
    ring
  · rfl

theorem axis_parity (x) : axis (parity x) = parity (axis x) := by
  funext i; fin_cases i
  · rfl
  · rfl
  · rfl
  · exact (neg_zero (G := K)).symm

theorem dr_dot_axis (x) : dr x ⬝ᵥ axis x = 0 := by
  rw [dotProduct, Fin.sum_univ_four]
  let a := (srad x)⁻¹
  change 0 * 0 + a * x 1 * -x 2 + a * x 2 * x 1 + a * x 3 * 0 = 0
  ring

theorem tang_axis (n T) : tang n *ᵥ axis (face T n) = axis (face T n) := by
  rw [tang_mulVec, ← dr_face T, dr_dot_axis, zero_smul, sub_zero]

/-- Converting back from a pure time shift. -/
theorem clock_eq (T x) : ktx T (ksp x) = shiftT (T - x 0) x := by
  rw [shiftT, add_sub_cancel]

variable [AxK.Theory]

theorem tang_dt (n) : tang n *ᵥ dt = dt := by
  rw [tang_mulVec, dotProduct_comm, dt_dotProduct, normal_zero, zero_smul, sub_zero]

theorem rotM_parityM (φ) : rotM φ * parityM = parityM * rotM φ := by
  refine ext_of_mulVec_single fun i => ?_
  simp only [← mulVec_mulVec, parityM_mulVec, rotM_mulVec, parity_rot]

theorem moveM_comp (b c φ ψ) : moveM (b ^^ c) (φ + ψ) = moveM b φ * moveM c ψ := by
  cases b <;> cases c
  · exact rotM_add _ _
  · change parityM * rotM _ = rotM φ * (parityM * rotM ψ)
    rw [rotM_add, ← Matrix.mul_assoc _ _ (rotM ψ), ← rotM_parityM, Matrix.mul_assoc]
  · change parityM * rotM _ = parityM * rotM φ * rotM ψ
    rw [rotM_add, Matrix.mul_assoc]
  · change rotM _ = parityM * rotM φ * (parityM * rotM ψ)
    rw [rotM_add, ← rotM_parityM, Matrix.mul_assoc,
      ← Matrix.mul_assoc parityM, parityM_mul_self, Matrix.one_mul]

theorem moveM_zero : moveM false 0 = 1 := rotM_zero

theorem moveM_parity : moveM true 0 = parityM := by
  change parityM * rotM _ = _
  rw [rotM_zero, Matrix.mul_one]

theorem transpose_moveM (b φ) : (moveM b φ)ᵀ = moveM b (-φ) := by
  cases b
  · exact transpose_rotM _
  · change (parityM * _)ᵀ = parityM * rotM _
    rw [transpose_mul, transpose_rotM, transpose_parityM, rotM_parityM]

theorem moveM_orth (b φ) : (moveM b φ)ᵀ * moveM b φ = 1 := by
  rw [transpose_moveM, ← moveM_comp, neg_add_cancel, Bool.xor_self, moveM_zero]

theorem orth_moveM (b φ) : moveM b φ * (moveM b φ)ᵀ = 1 := by
  rw [transpose_moveM, ← moveM_comp, add_neg_cancel, Bool.xor_self, moveM_zero]

theorem det_moveM (b φ) : (moveM b φ).det = if b then -1 else 1 := by
  cases b
  · exact det_rotM _
  · change (parityM * _).det = -1
    rw [det_mul, det_parityM, det_rotM, mul_one]

theorem price_moveM (b φ) : Price 0 (moveM b φ) := by
  cases b
  · exact price_rotM _
  · simpa only [zero_add] using! price_parityM.matMul (price_rotM φ)

theorem moveM_act (b φ x) :
    moveM b φ *ᵥ x = if b then parity (rot φ x) else rot φ x := by
  cases b
  · exact rotM_mulVec _ _
  · change (parityM * _) *ᵥ x = parity (rot φ x)
    rw [← mulVec_mulVec, parityM_mulVec, rotM_mulVec]

theorem moveM_time (b φ x) : (moveM b φ *ᵥ x) 0 = x 0 := by
  rw [moveM_act]
  split <;> rfl

theorem dt_moveM (b φ) : dt ᵥ* moveM b φ = dt := by
  funext i
  have e := moveM_time b φ (Pi.single i 1)
  rw [← dt_dotProduct (_ *ᵥ _), dotProduct_mulVec, dotProduct_single, mul_one,
    ← dt_dotProduct (Pi.single i 1), dotProduct_single, mul_one] at e
  exact e

theorem moveM_dt (b φ) : moveM b φ *ᵥ dt = dt := by
  rw [← vecMul_transpose, transpose_moveM, dt_moveM]

theorem moveM_shiftT (b φ t x) :
    moveM b φ *ᵥ shiftT t x = shiftT t (moveM b φ *ᵥ x) := by
  rw [shiftT_eq_add_smul, shiftT_eq_add_smul, mulVec_add, mulVec_smul, moveM_dt]

theorem srad_moveM (b φ x) : srad (moveM b φ *ᵥ x) = srad x := by
  rw [moveM_act]
  split
  · rw [srad_parity, srad_rot]
  · exact srad_rot ..

theorem dr_moveM (b φ x) : dr (moveM b φ *ᵥ x) = moveM b φ *ᵥ dr x := by
  rw [moveM_act, moveM_act]
  split
  · rw [dr_parity, dr_rot]
  · rw [dr_rot]

theorem axis_moveM (b φ x) : axis (moveM b φ *ᵥ x) = moveM b φ *ᵥ axis x := by
  rw [moveM_act, moveM_act]
  split
  · rw [axis_parity, axis_rot]
  · rw [axis_rot]

theorem moveM_normal (b φ n) : moveM b φ *ᵥ normal n = normal (move b φ n) := by
  rw [moveM_act, move, normal, rot_tx]
  split
  · rw [parity, ksp_ktx]
    rfl
  · rfl

theorem moveM_normal' (b φ n) :
    (moveM b φ)ᵀ *ᵥ normal (move b φ n) = normal n := by
  rw [← moveM_normal, mulVec_mulVec, moveM_orth, one_mulVec]

theorem moveM_tang (b φ n) :
    moveM b φ * tang n = tang (move b φ n) * moveM b φ :=
  tang_comm (moveM_normal ..) (moveM_normal' ..)

theorem moveM_ray (b φ t n r) :
    moveM b φ *ᵥ ktx t ((r : K) • n.val) = ktx t (r • (move b φ n).val) := by
  have e (n : KS2) : ktx t (r • n.val) = shiftT t (r • normal n) := by
    rw [normal, ← ktx_smul, mul_zero, shiftT, ksp_ktx, ktx_zero, zero_add]
  rw [e, e, moveM_shiftT, mulVec_smul, moveM_normal]

theorem moveM_face (b φ T n) :
    moveM b φ *ᵥ face T n = face T (move b φ n) :=
  moveM_ray ..

omit [AxK.Theory] in
theorem normal_inj : Function.Injective normal :=
  fun n m h => Subtype.ext (by simpa only [normal, ksp_ktx] using congrArg ksp h)

theorem move_comp (b c φ ψ n) : move (b ^^ c) (φ + ψ) n = move b φ (move c ψ n) := by
  apply normal_inj
  rw [← moveM_normal, moveM_comp, ← mulVec_mulVec, moveM_normal, moveM_normal]

theorem move_zero (n) : move false 0 n = n := by
  apply normal_inj
  rw [← moveM_normal, moveM_zero, one_mulVec]

theorem move_parity (n) : move true 0 n = -n :=
  congrArg Neg.neg (move_zero n)

theorem move_neg_move (b φ n) : move b (-φ) (move b φ n) = n := by
  rw [← move_comp, neg_add_cancel, Bool.xor_self, move_zero]

theorem move_move_neg (b φ n) : move b φ (move b (-φ) n) = n := by
  rw [← move_comp, add_neg_cancel, Bool.xor_self, move_zero]

theorem kArea_move [KAreaSym] {B R : Type}
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R]
    (b φ) {f : KS2 → B} (hf : Lifts f) :
    (∫ᶻ n, f (move b φ n) ∂kArea2) = integralZ kArea2 f := by
  apply kArea_comp_matrix ((moveM b φ).submatrix Fin.succ Fin.succ) (move b φ) hf
  intro n
  funext i
  have e := congrFun (moveM_normal b φ n) (Fin.succ i)
  rw [mulVec, dotProduct, Fin.sum_univ_succ, normal_zero, mul_zero, zero_add] at e
  simp only [normal, ktx_succ] at e
  exact e.symm

/-! ## Time kicks -/

theorem det_kick (l v x) : (kick l v x).det = l := by
  rw [kick, rate, det_one_add_vecMulVec, dt_dotProduct, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, dt_zero, axis_zero, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]
  abel

theorem rate_mulVec (l v x y) :
    rate l v x *ᵥ y = y 0 • (l • dt + v • axis x) := by
  rw [rate, vecMulVec_mulVec, op_smul_eq_smul, dt_dotProduct]

theorem kick_mulVec (l v x y) :
    kick l v x *ᵥ y = y + y 0 • ((l - 1) • dt + v • axis x) := by
  rw [kick, add_mulVec, one_mulVec, rate_mulVec]

theorem kick_time (l v x y) : (kick l v x *ᵥ y) 0 = l * y 0 := by
  rw [kick_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, dt_zero, axis_zero, smul_eq_mul]
  ring

omit [AxK.Theory] in
theorem kick_one (x) : kick 1 0 x = 1 := by
  rw [kick, rate, sub_self, zero_smul, zero_smul, add_zero, zero_vecMulVec, add_zero]

theorem kick_dt (l v x) : kick l v x *ᵥ dt = l • dt + v • axis x := by
  rw [kick_mulVec, dt_zero, one_smul, sub_smul, one_smul]
  abel

theorem kick_axis (l v x) : kick l v x *ᵥ axis x = axis x := by
  rw [kick_mulVec, axis_zero, zero_smul, add_zero]

theorem kick_dr (l v x) : kick l v x *ᵥ dr x = dr x := by
  rw [kick_mulVec, dr_zero, zero_smul, add_zero]

theorem kick_dr' (l v x) : (kick l v x)ᵀ *ᵥ dr x = dr x := by
  rw [kick, rate, transpose_add, transpose_one, transpose_vecMulVec, add_mulVec,
    one_mulVec, vecMulVec_mulVec, op_smul_eq_smul, add_dotProduct, smul_dotProduct,
    smul_dotProduct, dt_dotProduct, dr_zero, dotProduct_comm, dr_dot_axis, smul_zero,
    smul_zero, add_zero, zero_smul, add_zero]

theorem kick_tang (l v T n) :
    kick l v (face T n) * tang n = tang n * kick l v (face T n) :=
  tang_comm (by rw [← dr_face T, kick_dr]) (by rw [← dr_face T, kick_dr'])

theorem rate_kick (l v r w x) :
    rate l v x * kick r w x = rate (r*l) (r*v) x := by
  refine ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec, rate_mulVec, kick_time, rate_mulVec, mul_smul r l, mul_smul r v,
    ← smul_add, ← mul_smul, mul_comm r]

theorem kick_comp (l v r w x) :
    kick l v x * kick r w x = kick (r*l) (r*v+w) x := by
  rw [kick, Matrix.add_mul, Matrix.one_mul, rate_kick]
  refine ext_of_mulVec_single fun i => ?_
  rw [add_mulVec, kick_mulVec, rate_mulVec, kick_mulVec, add_assoc, ← smul_add,
    mul_sub, mul_one, sub_smul, sub_smul, sub_smul, add_smul]
  congr 2
  abel

theorem moveM_rate (b φ l v x) :
    moveM b φ * rate l v x = rate l v (moveM b φ *ᵥ x) * moveM b φ := by
  rw [rate, rate, mul_vecMulVec, vecMulVec_mul, mulVec_add, mulVec_smul, mulVec_smul,
    moveM_dt, axis_moveM, dt_moveM]

theorem moveM_kick (b φ l v x) :
    moveM b φ * kick l v x = kick l v (moveM b φ *ᵥ x) * moveM b φ := by
  rw [kick, kick, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, moveM_rate]

theorem tang_rate (l v T n) :
    tang n * rate l v (face T n) = rate l v (face T n) := by
  rw [rate, mul_vecMulVec, mulVec_add, mulVec_smul, mulVec_smul, tang_dt, tang_axis]

theorem rate_tang (l v T n) :
    rate l v (face T n) * tang n = rate l v (face T n) := by
  rw [rate, vecMulVec_mul, ← mulVec_transpose, transpose_tang, tang_dt]

omit [AxK.Theory] in
theorem dframe_eq_rate (a n T) :
    dframe a n = rate a.2.1 a.2.2 (face T n) := rfl

theorem frame_eq_kick (a n T) :
    frame a n = kick a.2.1 a.2.2 (face T n) * tang n := by
  rw [frame, dframe_eq_rate _ _ T, kick, Matrix.add_mul, Matrix.one_mul, rate_tang]
  change tang n + rate (a.2.1-1) (a.2.2-0) (face T n) = _
  rw [sub_zero]

theorem frame_tang (a n) : frame a n * tang n = frame a n := by
  rw [frame_eq_kick _ _ 0, Matrix.mul_assoc, tang_sq]

theorem dframe_tang (a n) : dframe a n * tang n = dframe a n :=
  rate_tang _ _ 0 _

end Rock
open Rock

/-! ## The map -/

variable {b : Bool} {f α : K → K} {x : KV 4}

namespace Rock

variable (b f α x)

theorem swing_time : swing b f α x 0 = f (x 0) := rfl

variable [AxK.Theory]

theorem swing_shift :
    swing b f α x = shiftT (f (x 0) - x 0) (moveM b (α (x 0)) *ᵥ x) := by
  rw [swing, clock_eq, moveM_time]

theorem srad_swing : srad (swing b f α x) = srad x := by
  rw [swing_shift, srad_shiftT, srad_moveM]

theorem dr_swing : dr (swing b f α x) = moveM b (α (x 0)) *ᵥ dr x := by
  rw [swing_shift, dr_shiftT, dr_moveM]

theorem axis_swing : axis (swing b f α x) = moveM b (α (x 0)) *ᵥ axis x := by
  rw [swing_shift, axis_shiftT, axis_moveM]

theorem swing_ray (T n r) :
    swing b f α (ktx T ((r : K) • n.val)) = ktx (f T) (r • (move b (α T) n).val) := by
  rw [swing, ktx_zero, moveM_ray, ksp_ktx]

theorem swing_face (T n) :
    swing b f α (face T n) = face (f T) (move b (α T) n) :=
  swing_ray ..

end Rock

namespace Screw

variable (s : Screw)

def clock (t : K) : K := s.t + s.lapse * (t - s.T)
def phase (t : K) : K := s.φ + s.spin * (t - s.T)

theorem map_eq : s.map = swing s.b s.clock s.phase := rfl

theorem clock_T : s.clock s.T = s.t := by rw [clock, sub_self, mul_zero, add_zero]
theorem phase_T : s.phase s.T = s.φ := by rw [phase, sub_self, mul_zero, add_zero]

theorem angle_eq (h : x 0 = s.T) : s.angle x = s.φ :=
  show s.phase (x 0) = _ by rw [h, phase_T]

theorem jac_eq (h : x 0 = s.T) : s.jac x = moveM s.b s.φ * kick s.lapse s.spin x := by
  rw [jac, s.angle_eq h]

theorem jac_face (n) :
    s.jac (face s.T n) = moveM s.b s.φ * kick s.lapse s.spin (face s.T n) :=
  s.jac_eq rfl

variable [AxK.Theory]

theorem map_face (n) : s.map (face s.T n) = face s.t (s.turn n) := by
  rw [map_eq, swing_face, clock_T, phase_T]
  rfl

theorem det_jac (x) : (s.jac x).det = (if s.b then -1 else 1) * s.lapse := by
  rw [jac, det_mul, det_moveM, det_kick]

theorem jac_dr (x) : s.jac x *ᵥ dr x = dr (s.map x) := by
  rw [jac, ← mulVec_mulVec, kick_dr, map_eq, dr_swing]
  rfl

theorem jac_dr' (x) : (s.jac x)ᵀ *ᵥ dr (s.map x) = dr x := by
  have e : s.angle x = s.phase (x 0) := rfl
  rw [jac, transpose_mul, ← mulVec_mulVec, map_eq, dr_swing, e,
    mulVec_mulVec (dr x), moveM_orth, one_mulVec, kick_dr']

theorem jac_normal (n) : s.jac (face s.T n) *ᵥ normal n = normal (s.turn n) := by
  rw [← dr_face s.T, jac_dr, map_face, dr_face]

theorem jac_normal' (n) : (s.jac (face s.T n))ᵀ *ᵥ normal (s.turn n) = normal n := by
  rw [← dr_face s.t, ← map_face, jac_dr', dr_face]

theorem jac_tang (n) : s.jac (face s.T n) * tang n = tang (s.turn n) * s.jac (face s.T n) :=
  tang_comm (s.jac_normal n) (s.jac_normal' n)

theorem frame_jac (a n) :
    frame a (s.turn n) * s.jac (face s.T n) = moveM s.b s.φ * frame (s.knob a) n := by
  rw [frame_eq_kick _ _ s.T, frame_eq_kick _ _ s.T, Matrix.mul_assoc, ← jac_tang,
    jac_face, turn, ← moveM_face, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc (kick _ _ _) (moveM _ _), ← moveM_kick,
    Matrix.mul_assoc _ (kick _ _ _) (kick _ _ _), kick_comp, Matrix.mul_assoc]
  rfl

theorem dframe_jac (a n) :
    dframe a (s.turn n) * s.jac (face s.T n) = moveM s.b s.φ * dframe (s.dknob a) n := by
  rw [dframe_eq_rate _ _ s.T, dframe_eq_rate _ _ s.T, jac_face, turn, ← moveM_face,
    ← Matrix.mul_assoc, ← moveM_rate, Matrix.mul_assoc, rate_kick]
  rfl

end Screw

end Screen.Kin
end

/-! ## Jacobian tools

As in `Cal.ZoomTheory`, here with minimal API prerequisites.
-/

section
namespace ZoomCalc

open Matrix Cal

variable [Zoom] [ArcTheory]
variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

theorem HolAt.difZ_eq_sum_DR {A : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A]
    {f : (ι → K) → A} {x} (hf : HolAt f x) (v) :
    difZ f x v = ∑ i, v i • D i f x := by
  simp only [D_zoom, ← hf.difZ_dir_smul, ← hf.difZ_dir_sum]
  congr 1
  funext i
  simp [Pi.single_apply]

variable [Finite κ] {f : (ι → K) → κ → K} {x : ι → K}

theorem HolAt.difZ_eq_JacR (hf : HolAt f x) (v) :
    difZ f x v = Jac f x *ᵥ v := by
  funext i
  rw [← hf.difZ_apply, (hf.apply i).difZ_eq_sum_DR, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem HolAt.hasDifZ_JacR (hf : HolAt f x) (v) :
    HasDifZ f x v (Jac f x *ᵥ v) := by
  rw [← hf.difZ_eq_JacR]
  exact hf.hasDifZ v

theorem HolAt.Jac_eqR (hf : HolAt f x) {A} (h : ∀ v, HasDifZ f x v (A *ᵥ v)) :
    Jac f x = A :=
  ext_of_mulVec_single fun _ => (hf.hasDifZ_JacR _).uniq (h _)

theorem HolAt.thenAtR {A B C : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Arcs C]
    {u : A → B} {z} {v : B → C} (hu : HolAt u z) (hv : HolAt v (u z)) :
    HolAt (fun y => v (u y)) z :=
  hv.comp hu

end ZoomCalc
end

namespace Screen.Kin

open ZoomCalc AxK StageFloor Cal Matrix Set Filter

variable [Zoom] [AxK.Theory]
variable {b : Bool} {f α : K → K} {x : KV 4}

namespace Rock

theorem lifts_moveM (b) : Lifts (moveM b) := by
  cases b
  · exact model_rotM.lifts
  · exact (LiftsOn.const _).matMul model_rotM.lifts

theorem hol_moveM (b φ) : Hol (moveM b) (disc 0 φ) := by
  cases b
  · exact hol_rotM φ
  · exact (Hol.const _).matMulZ (hol_rotM φ)

theorem holAt_moveM (b φ) : HolAt (moveM b) φ := ⟨0, hol_moveM ..⟩

theorem swing_add (b f α) : swing b f α = fun x =>
    moveM b (α (x 0)) *ᵥ x + (f (x 0) - x 0) • dt :=
  funext fun _ => (swing_shift ..).trans (shiftT_eq_add_smul ..)

variable [ArcTheory]

theorem holAt_swing (b) (hf : HolAt f (x 0)) (ha : HolAt α (x 0)) :
    HolAt (swing b f α) x := by
  have t : HolAt (fun y => y 0) x := HolAt.id.apply _
  rw [swing_add]
  have m := (t.thenAtR ha).thenAtR (holAt_moveM b _)
  exact (m.mulVecZ .id).add (((t.thenAtR hf).sub t).smul (.const _))

/-- Generator. Use a right shift in the angle. -/
theorem difZ_moveM (b φ x) :
    difZ (moveM b) φ 1 *ᵥ x = moveM b φ *ᵥ axis x := by
  have e : (fun t => moveM b (φ+t) *ᵥ x) = fun t => moveM b φ *ᵥ rot t x := by
    funext t
    rw [← rotM_mulVec, mulVec_mulVec]
    change _ = (moveM b φ * moveM false t) *ᵥ _
    rw [← moveM_comp, Bool.xor_false]
  have h := (((HasDifZ.const φ).add (HasDifZ.id (x := 0) (v := 1))).comp
    (holAt_moveM b _)).mulVecZ (.const x)
  rw [e, mulVec_zero, add_zero, add_zero, zero_add] at h
  have r : HolAt (fun t => rot t x) 0 :=
    ⟨0, fun _ g m => hol_rot 0 (g.pair (.const x)) fun _ a => ⟨m a, trivial⟩⟩
  have k := (HasDifZ.const (moveM b φ)).mulVecZ (r.hasDifZ 1)
  rw [difZ_rot, rot_zero, zero_mulVec, zero_add] at k
  exact h.uniq k

theorem difZ_moveM_dir (b φ x u) :
    difZ (moveM b) φ u *ᵥ x = u • (moveM b φ *ᵥ axis x) := by
  rw [(holAt_moveM ..).difZ_eq_smul, smul_mulVec, difZ_moveM]

theorem jac_swing (b) (hf : HolAt f (x 0)) (ha : HolAt α (x 0)) :
    Jac (swing b f α) x = (frameAt b f α (x 0)).jac x := by
  refine (holAt_swing b hf ha).Jac_eqR fun v => ?_
  have t := HasDifZ.id (x := x) (v := v)
  have m := ((t.apply 0).comp ha).comp (holAt_moveM b _)
  have h := (m.mulVecZ t).add ((((t.apply 0).comp hf).sub (t.apply 0)).smul (.const dt))
  rw [smul_zero, add_zero, difZ_moveM_dir, hf.difZ_eq_smul, ha.difZ_eq_smul,
    smul_eq_mul, smul_eq_mul] at h
  rw [swing_add, Screw.jac_eq _ rfl, ← mulVec_mulVec, kick_mulVec, mulVec_add, mulVec_smul,
    mulVec_add, mulVec_smul, moveM_dt, mulVec_smul, smul_add, smul_smul, smul_smul,
    mul_sub, mul_one]
  dsimp only [frameAt]
  rw [← add_assoc (_ *ᵥ v), add_comm (_ *ᵥ v + _), ← add_assoc]
  exact h

end Rock

/-! ## Regularity -/

namespace Rock

section Turn

theorem move_val (b φ n) : (move b φ n).val = ksp (moveM b φ *ᵥ normal n) := by
  rw [moveM_normal, normal, ksp_ktx]

theorem arc_move (b) {φ : K → K} {n : K → KS2}
    (hm : Arc (fun z => moveM b (φ z))) (hn : Arc n) :
    Arc (fun z => move b (φ z) (n z)) := by
  rw [KSph.arc_iff] at hn ⊢
  simp only [move_val]
  exact (hm.mulVecZ ((Arc.const 0).ktx hn)).ksp

variable [KGeom]

omit [AxK.Theory] in
theorem lifts_val : Lifts (fun n : KS2 => n.val) :=
  (tightZ_ksph_val 2).lifts.mono subset_kThick

theorem lifts_move (b) : Lifts (Function.uncurry (move b)) := by
  let f := Function.uncurry (move b)
  have h : Lifts (fun x => (f x).val) := by
    simp only [f, Function.uncurry, move_val]
    exact lifts_sp ((LiftsOn.id.fst.post (lifts_moveM b)).mulVec
      (lifts_tx (.const 0) (LiftsOn.id.snd.post lifts_val)))
  exact ((tightZ_toSph 2).lifts.comp h
    (fun _ _ => subset_kThick (exactPrice_ksph_val _))).congr fun _ _ => KSph.toSph_val_self _

theorem tight_move (b φ) : TightZ (move b φ) where
  lifts := ((LiftsOn.const φ).pair .id).post (lifts_move b)
  hol := fun _ h _ => arc_move b (.const _) h
  mapsTo_thick := by
    intro r _ n _ m hm
    rw [KSph.mem_kBall_iff, mem_disc] at hm ⊢
    obtain ⟨q, hq, h⟩ := hm
    rw [move_val, move_val, ← ksp_sub, ← mulVec_sub, normal, normal, ← ktx_sub, sub_self]
    exact ((price_moveM b φ).mulVec (Price.zero.ktx h)).ksp.high (by rwa [zero_add])

end Turn

theorem smooth_moveM (b) : SmoothZ (moveM b) univ :=
  RegularZ.smoothZ (r := 0)
    ⟨(lifts_moveM b).mono (subset_univ _), fun x _ => hol_moveM b x⟩

omit [AxK.Theory] in
theorem compact_site [GenericTheory] [KGeom] (T) : CompactZ (site T) := by
  rw [site, ← image_univ]
  apply (compactZ_ksph _).image
  exact lifts_tx (.const T) ((LiftsOn.const (3 : K)).smul lifts_val)

theorem smooth_swing [GenericTheory] {S : Set (KV 4)} {I : Set K}
    (b) (hs : CompactZ S) (ht : MapsTo (fun x => x 0) S I)
    (hf : SmoothZ f I) (ha : SmoothZ α I) :
    SmoothZ (swing b f α) S := by
  have i : SmoothZ (fun x => x) S := TightZ.id.smoothZ
  have t := i.apply 0
  have m := (smooth_moveM b).comp (ha.comp t hs ht) hs (mapsTo_univ ..)
  rw [swing_add]
  refine SmoothZ.add ?_ (((hf.comp t hs ht).sub t).smul (.const dt))
  apply m.map₂ i
  exact fun _ a b => ⟨a.lifts.mulVec b.lifts, fun x h => (a.hol x h).mulVecZ (b.hol x h)⟩

end Rock

open Rock

namespace Screw

variable (s : Screw)

section

omit [AxK.Theory]

theorem smooth_clock : SmoothZ s.clock univ :=
  (.add (.const _) (.mul (.const _) (TightZ.id.smoothZ.sub (.const _))))

theorem smooth_phase : SmoothZ s.phase univ :=
  (.add (.const _) (.mul (.const _) (TightZ.id.smoothZ.sub (.const _))))

theorem holAt_clock (t) : HolAt s.clock t :=
  (.add (.const _) (.mul (.const _) (HolAt.id.sub (.const _))))

theorem holAt_phase (t) : HolAt s.phase t :=
  (.add (.const _) (.mul (.const _) (HolAt.id.sub (.const _))))

private theorem diff_line (a b c t : K) :
    difZ (fun u => a + b * (u-c)) t 1 = b := by
  have h := ((HasDifZ.const a).add ((HasDifZ.const b).mul
    ((HasDifZ.id (x := t) (v := 1)).sub (.const c)))).difZ
  rwa [zero_add, zero_mul, zero_add, sub_zero, mul_one] at h

theorem difZ_clock (t) : difZ s.clock t 1 = s.lapse := diff_line ..
theorem difZ_phase (t) : difZ s.phase t 1 = s.spin := diff_line ..

theorem frameAt_eq : frameAt s.b s.clock s.phase s.T = s := by
  rw [frameAt, clock_T, phase_T, difZ_clock, difZ_phase]

end

theorem smooth_map [GenericTheory] {S : Set (KV 4)} (hs : CompactZ S) :
    SmoothZ s.map S := by
  rw [map_eq]
  exact smooth_swing s.b hs (mapsTo_univ ..) s.smooth_clock s.smooth_phase

variable [ArcTheory]

theorem holAt_map (x) : HolAt s.map x := by
  rw [map_eq]
  exact holAt_swing s.b (s.holAt_clock _) (s.holAt_phase _)

theorem jac_map (x) : Jac s.map x = s.jac x := by
  rw [map_eq, jac_swing _ (s.holAt_clock _) (s.holAt_phase _), jac_eq _ rfl,
    frameAt, difZ_clock, difZ_phase]
  rfl

theorem warp_map [GenericTheory] [KGeom] (hl : 0 < s.lapse) : Warp s s.map := by
  refine ⟨s.smooth_map (compact_site _), hl, ?_, s.clock, s.phase,
    (s.smooth_clock.pair s.smooth_phase).mono (subset_univ _), s.frameAt_eq, ?_⟩
  · intro n
    rw [jac_map, det_jac]
    dsimp only
    split
    · rw [neg_one_mul]; exact neg_lt_zero.mpr hl
    · rw [one_mul]; exact hl
  · rw [map_eq]
    exact .of_forall fun t n => swing_face ..

end Screw

/-! ## Tangency of general charts -/

namespace Rock

open Kiosk (pointer)

/-- Euclidean projection to radius three. -/
def onto (x : KV 4) : KV 4 := face (x 0) (pointer x)

omit [AxK.Theory] in
theorem onto_face (T n) : onto (face T n) = face T n := by rw [onto, ptr_face, face_zero]

section

omit [AxK.Theory]

theorem space_ray (x) : srad x • (pointer x).val = ksp x := by
  rw [srad_eq]
  exact KSph.krad_smul_toSph _

theorem dr_eq_normal (hx : srad x ≠ 0) : dr x = normal (pointer x) := by
  rw [dr, ← space_ray, inv_smul_smul₀ hx]
  rfl

theorem onto_eq (hx : srad x ≠ 0) : onto x = x + (3 - srad x) • dr x := by
  rw [onto, dr_eq_normal hx, face, normal]
  refine ktx_ext ?_ ?_
  · rw [ktx_zero, Pi.add_apply, Pi.smul_apply, ktx_zero, smul_zero, add_zero]
  · rw [ksp_ktx, ksp_add, ksp_smul, ksp_ktx, sub_smul, space_ray, add_sub_cancel]

end

omit [AxK.Theory] in
theorem low_face (T n) : Low 0 (srad (face T n)) := by rw [srad_face]; zprice []

theorem onto_germ (T n) :
    (fun x => x + (3 - srad x) • dr x) =ᶠ[nhdsZ (face T n)] onto := by
  filter_upwards [disc_mem_nhdsZ 0] with x hx
  refine (onto_eq ?_).symm
  intro h
  apply low_face T n
  obtain ⟨q, hq, hx⟩ := mem_disc.mp hx
  have g := (price_srad_sub hx).neg.high hq
  rwa [h, zero_sub, neg_neg] at g

theorem holAt_dr_face (T n) : HolAt dr (face T n) :=
  ⟨_, hol_dr (low_face T n)⟩

theorem holAt_srad_face (T n) : HolAt srad (face T n) :=
  ⟨_, hol_srad (low_face T n)⟩

theorem holAt_onto (T n) : HolAt onto (face T n) :=
  (HolAt.id.add (((HolAt.const 3).sub (holAt_srad_face T n)).smul (holAt_dr_face ..))).congr
    (onto_germ ..)

variable [ArcTheory]

theorem hasDifZ_onto (T n v) : HasDifZ onto (face T n) v (tang n *ᵥ v) := by
  have h := HasDifZ.id.add
    (((HasDifZ.const 3).sub ((holAt_srad_face T n).hasDifZ v)).smul
      ((holAt_dr_face ..).hasDifZ v))
  have p : 0 < srad (face T n) := by rw [srad_face]; norm_num
  rw [difZ_srad p, srad_face, sub_self, zero_smul, add_zero, dr_face, zero_sub,
    neg_smul, ← sub_eq_add_neg, ← tang_mulVec] at h
  exact h.congr (onto_germ ..)

variable {T : K} {n : KS2} {A : Type}

omit [AxK.Theory] in
theorem onto_germ_congr {u v : KV 4 → A}
    (e : ∀ᶠ t in nhdsZ T, ∀ m, u (face t m) = v (face t m)) :
    (fun y => u (onto y)) =ᶠ[nhdsZ (face T n)] fun y => v (onto y) := by
  have d := ((HolAt.id (x := face T n)).apply 0).contAtZ.tendsto
  rw [face_zero] at d
  exact (d.eventually e).mono fun y g => g (pointer y)

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem through_onto {u : KV 4 → A} (h : HolAt u (face T n)) (v) :
    HasDifZ (fun y => u (onto y)) (face T n) v
      (difZ u (face T n) (tang n *ᵥ v)) := by
  have k : HolAt u (onto (face T n)) := by rwa [onto_face]
  have d := (hasDifZ_onto T n v).comp k
  rwa [onto_face] at d

theorem difZ_tang_congr {u v : KV 4 → A}
    (hu : HolAt u (face T n)) (hv : HolAt v (face T n))
    (e : (fun y => u (onto y)) =ᶠ[nhdsZ (face T n)] fun y => v (onto y)) (z) :
    difZ u (face T n) (tang n *ᵥ z) = difZ v (face T n) (tang n *ᵥ z) :=
  ((through_onto hu z).congr e).uniq (through_onto hv z)

theorem jac_tang_congr {ι : Type} [Finite ι] {u v : KV 4 → ι → K}
    (hu : HolAt u (face T n)) (hv : HolAt v (face T n))
    (e : (fun y => u (onto y)) =ᶠ[nhdsZ (face T n)] fun y => v (onto y)) :
    Jac u (face T n) * tang n = Jac v (face T n) * tang n := by
  refine ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← hu.difZ_eq_JacR, ← hv.difZ_eq_JacR]
  exact difZ_tang_congr hu hv e _

end Rock
end Screen.Kin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
