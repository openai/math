module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Drift

/-!
# Changing origins in red packets

Time increment convention throughout: a TT word at a given origin is moved
to an origin `t` later by `r.move t`. If just the input (resp. output) channel
is TT, use `moveIn` (resp. `moveOut`); with neither, just scale. This convention
also works for a physical operator on an instantaneous profile, moving it
into a packet's coordinates by the increment (page time − current time).

All these maps are multiplicative, with types matched at composition. The
coefficient size factor is exponential in minus the gain times elapsed
time in longitudinal units (the ν rate in this part of the manuscript is
minus the gain).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Rates

set_option autoImplicit false
@[expose] public section
noncomputable section

open Weyl
open scoped Matrix.Norms.Elementwise

local notation "T" => Fin 2

variable {m n : Type} (r : Rates) (t : ℝ)

def moveIn : WOp m T →ₗ[ℝ] WOp m T :=
  (WOp.mulₗ.flip (WOp.C (r.rot (-t)))).comp (WOp.scaleₗ (t • r.speed))

def moveOut : WOp T m →ₗ[ℝ] WOp T m :=
  (WOp.mulₗ (WOp.C (r.rot t))).comp (WOp.scaleₗ (t • r.speed))

def move : WOp T T →ₗ[ℝ] WOp T T :=
  (WOp.mulₗ.flip (WOp.C (r.rot (-t)))).comp (r.moveOut t)

variable (X : WOp m T) (Y : WOp T n) (W : WOp T T)

lemma moveIn_def : r.moveIn t X = X.scale (t • r.speed) * WOp.C (r.rot (-t)) := rfl
lemma moveOut_def : r.moveOut t Y = WOp.C (r.rot t) * Y.scale (t • r.speed) := rfl

lemma move_def : r.move t W =
    WOp.C (r.rot t) * W.scale (t • r.speed) * WOp.C (r.rot (-t)) := rfl

lemma move_via_in : r.move t W = WOp.C (r.rot t) * r.moveIn t W :=
  WOp.mul_assoc ..

lemma move_via_out : r.move t W = r.moveOut t W * WOp.C (r.rot (-t)) := rfl

/-! ### Scalar factor -/

def moveFactor (z : Mono) : ℝ := Real.exp (-z.gain (t • r.speed))

lemma moveFactor_pos (z) : 0 < r.moveFactor t z := Real.exp_pos _

lemma Valid.moveFactor_eq {a : ℕ} {r : Rates} (h : r.Valid a) (t : ℝ) (z : Mono) :
    r.moveFactor t z = Real.exp (-(t*r.κ)*z.gain r.weight) := by
  have e : r.κ • r.weight = r.speed := funext h.κ_mul_weight
  rw [moveFactor, ← e, smul_smul, Mono.smul_gain, neg_mul]

@[simp] lemma moveFactor_zero (z : Mono) : r.moveFactor 0 z = 1 := by simp [moveFactor]

lemma moveFactor_add (s : ℝ) (z : Mono) :
    r.moveFactor (t+s) z = r.moveFactor t z * r.moveFactor s z := by
  rw [moveFactor,moveFactor,moveFactor,add_smul,Mono.add_gain,neg_add,Real.exp_add]

@[simp] lemma moveFactor_neg (z : Mono) : r.moveFactor (-t) z = (r.moveFactor t z)⁻¹ := by
  rw [moveFactor,moveFactor,neg_smul,Mono.neg_gain,Real.exp_neg]

lemma Valid.abs_gain_le {a : ℕ} {r : Rates} (h : r.Valid a) (z : Mono) :
    |z.gain r.weight| ≤ z.depth := by
  rw [Mono.depth,← Finset.sum_add_distrib,Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_pos (h.weight_pos i),Nat.cast_add]
  refine (mul_le_of_le_one_right (abs_nonneg _) (h.weight_le_one i)).trans ?_
  simpa using abs_sub (z.p i : ℝ) (z.d i)

/-! ### Composition -/

private lemma C_rot_mul (s : ℝ) :
    WOp.C (r.rot t) * WOp.C (r.rot s) = WOp.C (r.rot (t+s)) := by
  rw [rot_add]
  exact WOp.C_mul_single ..

private lemma C_rot_rotate :
    WOp.C (r.rot (-t)) * WOp.C (r.rot t) = 1 := by rw [C_rot_mul]; simp

variable [Fintype m] [Fintype n]

private lemma neutral (A : WOp m T) (B : WOp T n) :
    A * WOp.C (r.rot (-t)) * (WOp.C (r.rot t) * B) = A * B := by
  rw [← WOp.mul_assoc _ _ B,WOp.mul_assoc A (WOp.C _) (WOp.C _), C_rot_rotate,WOp.mul_one]

lemma scale_mul_split : (X * Y).scale (t • r.speed) = r.moveIn t X * r.moveOut t Y := by
  rw [moveIn_def,moveOut_def,neutral,WOp.scale_mul]

lemma moveIn_mul : r.moveIn t (X * W) = r.moveIn t X * r.move t W := by
  rw [move_via_out, ← WOp.mul_assoc, ← scale_mul_split]
  exact moveIn_def ..

lemma moveOut_mul : r.moveOut t (W * Y) = r.move t W * r.moveOut t Y := by
  rw [move_via_in,WOp.mul_assoc,← scale_mul_split]
  exact moveOut_def ..

lemma move_mul (V : WOp T T) : r.move t (W * V) = r.move t W * r.move t V := by
  rw [move_via_in,moveIn_mul,← WOp.mul_assoc,← move_via_in]

lemma moveIn_mul' (A : WOp n m) :
    r.moveIn t (A * X) = A.scale (t • r.speed) * r.moveIn t X := by
  rw [moveIn_def,WOp.scale_mul,WOp.mul_assoc,moveIn_def]

lemma moveOut_mul' (A : WOp n m) :
    r.moveOut t (Y * A) = r.moveOut t Y * A.scale (t • r.speed) := by
  rw [moveOut_def,WOp.scale_mul,← WOp.mul_assoc,moveOut_def]

lemma move_mul' (A : WOp T m) :
    r.move t (A * X) = r.moveOut t A * r.moveIn t X := by
  rw [move_via_in,moveIn_mul',← WOp.mul_assoc,moveOut_def]

@[simp] lemma move_one : r.move t 1 = 1 := by
  rw [move_def,WOp.scale_one,WOp.mul_one,C_rot_mul]; simp

/-! ### Coefficients -/

lemma coeff_moveIn (z) :
    (r.moveIn t X).coeff z = r.moveFactor t z • (X.coeff z * r.rot (-t)) := by
  rw [moveIn_def,WOp.coeff_mul_C,WOp.coeff_scale,Matrix.smul_mul,moveFactor]

lemma coeff_moveOut (z) :
    (r.moveOut t Y).coeff z = r.moveFactor t z • (r.rot t * Y.coeff z) := by
  rw [moveOut_def,WOp.coeff_C_mul,WOp.coeff_scale,Matrix.mul_smul,moveFactor]

lemma coeff_move (z) :
    (r.move t W).coeff z = r.moveFactor t z • (r.rot t * W.coeff z * r.rot (-t)) := by
  rw [move_via_out,WOp.coeff_mul_C,coeff_moveOut,Matrix.smul_mul]

/-! ### Flow -/

@[simp] lemma moveIn_zero : r.moveIn 0 X = X := by
  simp [moveIn_def]

lemma moveIn_add (s : ℝ) : r.moveIn (t+s) X = r.moveIn t (r.moveIn s X) := by
  refine WOp.ext fun z => ?_
  rw [coeff_moveIn,coeff_moveIn,coeff_moveIn,moveFactor_add,mul_smul,
    Matrix.smul_mul, neg_add_rev, rot_add]
  simp only [Matrix.mul_assoc]

@[simp] lemma moveIn_neg_moveIn : r.moveIn (-t) (r.moveIn t X) = X := by
  rw [← moveIn_add]; simp

@[simp] lemma moveIn_moveIn_neg : r.moveIn t (r.moveIn (-t) X) = X := by
  rw [← moveIn_add]; simp

@[simp] lemma moveOut_zero : r.moveOut 0 Y = Y := by
  simp [moveOut_def]

lemma moveOut_add (s : ℝ) : r.moveOut (t+s) Y = r.moveOut t (r.moveOut s Y) := by
  refine WOp.ext fun z => ?_
  rw [coeff_moveOut,coeff_moveOut,coeff_moveOut,moveFactor_add,mul_smul,
    Matrix.mul_smul, rot_add]
  simp only [Matrix.mul_assoc]

@[simp] lemma moveOut_neg_moveOut : r.moveOut (-t) (r.moveOut t Y) = Y := by
  rw [← moveOut_add]; simp

@[simp] lemma moveOut_moveOut_neg : r.moveOut t (r.moveOut (-t) Y) = Y := by
  rw [← moveOut_add]; simp

@[simp] lemma move_zero : r.move 0 W = W := by
  simp [move_def]

lemma move_add (s : ℝ) : r.move (t+s) W = r.move t (r.move s W) := by
  refine WOp.ext fun z => ?_
  rw [coeff_move,coeff_move,coeff_move,moveFactor_add,mul_smul,
    Matrix.mul_smul, Matrix.smul_mul, neg_add_rev, rot_add, rot_add]
  simp only [Matrix.mul_assoc]

@[simp] lemma move_neg_move : r.move (-t) (r.move t W) = W := by
  rw [← move_add]; simp

@[simp] lemma move_move_neg : r.move t (r.move (-t) W) = W := by
  rw [← move_add]; simp

/-! ### Support -/

@[simp] lemma on_moveIn {P} : (r.moveIn t X).On P ↔ X.On P := by
  have u (s : ℝ) (Z : WOp m T) (h : Z.On P) : (r.moveIn s Z).On P :=
    WOp.on_iff.mpr fun z hz => by simp [coeff_moveIn,h.eq_zero hz]
  exact ⟨fun h => by simpa using u (-t) _ h, u t X⟩

@[simp] lemma depth_moveIn : (r.moveIn t X).depth = X.depth := by
  apply le_antisymm
  · rw [WOp.depth_le,on_moveIn]
    exact WOp.depth_le.mp le_rfl
  · rw [WOp.depth_le]
    exact (r.on_moveIn t X).mp (WOp.depth_le.mp le_rfl)

lemma moveIn_cut (P : Mono → Prop) :
    r.moveIn t (WOp.cut P X) = WOp.cut P (r.moveIn t X) := by
  classical
  refine WOp.ext fun z => ?_
  by_cases h : P z <;> simp [coeff_moveIn, h]

@[simp] lemma on_moveOut {P} : (r.moveOut t Y).On P ↔ Y.On P := by
  have u (s : ℝ) (Z : WOp T n) (h : Z.On P) : (r.moveOut s Z).On P :=
    WOp.on_iff.mpr fun z hz => by simp [coeff_moveOut,h.eq_zero hz]
  exact ⟨fun h => by simpa using u (-t) _ h, u t Y⟩

@[simp] lemma depth_moveOut : (r.moveOut t Y).depth = Y.depth := by
  apply le_antisymm
  · rw [WOp.depth_le,on_moveOut]
    exact WOp.depth_le.mp le_rfl
  · rw [WOp.depth_le]
    exact (r.on_moveOut t Y).mp (WOp.depth_le.mp le_rfl)

lemma moveOut_cut (P : Mono → Prop) :
    r.moveOut t (WOp.cut P Y) = WOp.cut P (r.moveOut t Y) := by
  classical
  refine WOp.ext fun z => ?_
  by_cases h : P z <;> simp [coeff_moveOut, h]

@[simp] lemma on_move {P} : (r.move t W).On P ↔ W.On P := by
  have u (s : ℝ) (Z : WOp T T) (h : Z.On P) : (r.move s Z).On P :=
    WOp.on_iff.mpr fun z hz => by simp [coeff_move,h.eq_zero hz]
  exact ⟨fun h => by simpa using u (-t) _ h, u t W⟩

@[simp] lemma depth_move : (r.move t W).depth = W.depth := by
  apply le_antisymm
  · rw [WOp.depth_le,on_move]
    exact WOp.depth_le.mp le_rfl
  · rw [WOp.depth_le]
    exact (r.on_move t W).mp (WOp.depth_le.mp le_rfl)

lemma move_cut (P : Mono → Prop) :
    r.move t (WOp.cut P W) = WOp.cut P (r.move t W) := by
  classical
  refine WOp.ext fun z => ?_
  by_cases h : P z <;> simp [coeff_move, h]

/-! ### Glint commutations

The surviving coefficients commute with rotations and keep their matrix
components under a change of origin.
-/

section

open Matrix Rotate Weyl.Hue

variable (a : ℕ) (z : Mono) (A : Mat 2 2)

lemma gleam_spin :
    r.rot t * gleam a z A * r.rot (-t) = gleam a z A := by
  have ej : r.rot t * J * r.rot (-t) = J := by
    rw [rot_mul_J,Matrix.mul_assoc,rot_mul_neg,Matrix.mul_one]
  by_cases h : z = 0 ∨ z.Drift a
  · rcases h with rfl|h
    · rw [gleam_zero,color_zero,color_one,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
        Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_one,rot_mul_neg,ej]
    · rw [gleam_drift A h,color_zero,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,rot_mul_neg]
  · simp [gleam_other A h]

private lemma tint_trace (B : Mat 2 2) :
    tint 0 B = 1/2 * B.trace ∧ tint 1 B = -(tint 0 (J*B)) := by
  rw [tint_zero,tint_one,tint_zero]
  simp [trace,Matrix.mul_apply,Fin.sum_univ_two]
  ring

private lemma tint_spin :
    tint 0 (r.rot t * A * r.rot (-t)) = tint 0 A ∧
      tint 1 (r.rot t * A * r.rot (-t)) = tint 1 A := by
  have e (B : Mat 2 2) : tint 0 (r.rot t * B * r.rot (-t)) = tint 0 B := by
    rw [(tint_trace _).1,trace_mul_comm,← Matrix.mul_assoc,rot_neg_mul,Matrix.one_mul,
      ← (tint_trace _).1]
  refine ⟨e A, ?_⟩
  rw [(tint_trace _).2,(tint_trace A).2,← Matrix.mul_assoc,← Matrix.mul_assoc,← rot_mul_J,
    Matrix.mul_assoc (r.rot t) J, e]

lemma spin_gleam :
    gleam a z (r.rot t * A * r.rot (-t)) = gleam a z A := by
  by_cases h : z = 0 ∨ z.Drift a
  · rcases h with rfl|h
    · rw [gleam_zero,gleam_zero,(tint_spin _ _ _).1,(tint_spin _ _ _).2]
    · rw [gleam_drift _ h,gleam_drift _ h,(tint_spin _ _ _).1]
  · rw [gleam_other _ h,gleam_other _ h]

lemma move_glint_eq :
    r.move t (WOp.glint a W) = (WOp.glint a W).scale (t • r.speed) :=
  WOp.ext fun z => by rw [coeff_move,WOp.coeff_scale,WOp.coeff_glint,gleam_spin,moveFactor]

lemma move_glint : r.move t (WOp.glint a W) = WOp.glint a (r.move t W) :=
  WOp.ext fun z => by
    rw [coeff_move,WOp.coeff_glint,WOp.coeff_glint,coeff_move,map_smul,gleam_spin,spin_gleam]

end

/-! ### Coefficient bounds -/

lemma norm_mul_two (A : Matrix m T ℝ) (B : Matrix T n ℝ) :
    ‖A * B‖ ≤ 2 * (‖A‖ * ‖B‖) := by
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
  rw [Matrix.mul_apply, Fin.sum_univ_two, two_mul]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  all_goals
    rw [norm_mul]
    exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
      (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)

lemma norm_mul_rot (A : Matrix m T ℝ) : ‖A * r.rot t‖ ≤ 2*‖A‖ :=
  (norm_mul_two ..).trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (norm_nonneg _) (r.norm_rot_le t)) (by norm_num))

lemma norm_rot_mul (B : Matrix T n ℝ) : ‖r.rot t * B‖ ≤ 2*‖B‖ :=
  (norm_mul_two ..).trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (r.norm_rot_le t)) (by norm_num))

lemma norm_spin (A : Mat 2 2) : ‖r.rot t * A * r.rot (-t)‖ ≤ 4*‖A‖ := by
  calc
    _ ≤ 2*‖r.rot t * A‖ := norm_mul_rot ..
    _ ≤ 2*(2*‖A‖) := mul_le_mul_of_nonneg_left (norm_rot_mul ..) (by norm_num)
    _ = _ := by ring

lemma norm_coeff_moveIn (z : Mono) :
    ‖(r.moveIn t X).coeff z‖ ≤ r.moveFactor t z * (2*‖X.coeff z‖) := by
  rw [coeff_moveIn,norm_smul,Real.norm_eq_abs,abs_of_pos (r.moveFactor_pos t z)]
  exact mul_le_mul_of_nonneg_left (norm_mul_rot ..) (r.moveFactor_pos t z).le

lemma norm_moveIn_le {c : ℝ} (h : ∀ z, r.moveFactor t z * ‖X.coeff z‖ ≤ c) :
    ‖r.moveIn t X‖ ≤ 2*c :=
  WOp.norm_le.mpr fun z => (norm_coeff_moveIn ..).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (h z) (by norm_num))

lemma norm_coeff_moveOut (z : Mono) :
    ‖(r.moveOut t Y).coeff z‖ ≤ r.moveFactor t z * (2*‖Y.coeff z‖) := by
  rw [coeff_moveOut,norm_smul,Real.norm_eq_abs,abs_of_pos (r.moveFactor_pos t z)]
  exact mul_le_mul_of_nonneg_left (norm_rot_mul ..) (r.moveFactor_pos t z).le

lemma norm_moveOut_le {c : ℝ} (h : ∀ z, r.moveFactor t z * ‖Y.coeff z‖ ≤ c) :
    ‖r.moveOut t Y‖ ≤ 2*c :=
  WOp.norm_le.mpr fun z => (norm_coeff_moveOut ..).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (h z) (by norm_num))

lemma norm_coeff_move (z : Mono) :
    ‖(r.move t W).coeff z‖ ≤ r.moveFactor t z * (4*‖W.coeff z‖) := by
  rw [coeff_move,norm_smul,Real.norm_eq_abs,abs_of_pos (r.moveFactor_pos t z)]
  exact mul_le_mul_of_nonneg_left (norm_spin ..) (r.moveFactor_pos t z).le

lemma norm_move_le {c : ℝ} (h : ∀ z, r.moveFactor t z * ‖W.coeff z‖ ≤ c) :
    ‖r.move t W‖ ≤ 4*c :=
  WOp.norm_le.mpr fun z => (norm_coeff_move ..).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (h z) (by norm_num))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Rates
