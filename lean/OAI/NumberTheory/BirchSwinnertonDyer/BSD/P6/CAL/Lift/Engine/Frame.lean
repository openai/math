module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Tiles

/-!
# Matrix lattice and the majorant
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Asymptotics Set MeasureTheory UpperHalfPlane
open CongruenceSubgroup
open scoped Topology ComplexConjugate ModularForm MatrixGroups Manifold Real
local notation "ii" => Complex.I

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

def level (M : Mat) : Prop := (32 : ℤ) ∣ M 1 0
def live (M : Mat) : Prop := level M ∧ Odd M.det
abbrev Rack := {M : Mat // level M}
abbrev Wire := {M : Mat // live M}

def topRow (M : Mat) : ℂ := M 0 0 * (cm : ℂ) + M 0 1
def botRow (M : Mat) : ℂ := M 1 0 * (cm : ℂ) + M 1 1

def strain (M : Mat) (v : ℂ) : ℂ := topRow M - v * botRow M
def scale (v : ℍ) : ℝ := 4 * cm.im * v.im
def R (M : Mat) (v : ℍ) : ℝ := ‖strain M v‖^2 / scale v
def S (M : Mat) (v : ℍ) : ℝ := ‖strain M (conj (v : ℂ))‖^2 / scale v
def Q (M : Mat) (v : ℍ) : ℝ := R M v + S M v

theorem scale_pos (v) : 0 < scale v :=
  mul_pos (mul_pos (by norm_num) cm.im_pos) v.im_pos

variable (M : Mat) (v : ℍ)

theorem strain_cont : Continuous (strain M) := by unfold strain; fun_prop
theorem scale_cont : Continuous scale := by unfold scale; fun_prop

theorem R_nn : 0 ≤ R M v := div_nonneg (sq_nonneg _) (scale_pos _).le
theorem S_nn : 0 ≤ S M v := div_nonneg (sq_nonneg _) (scale_pos _).le
theorem Q_nn : 0 ≤ Q M v := add_nonneg (R_nn ..) (S_nn ..)

theorem R_le : R M v ≤ Q M v := le_add_of_nonneg_right (S_nn ..)
theorem S_le : S M v ≤ Q M v := le_add_of_nonneg_left (R_nn ..)

theorem R_cont : Continuous (R M) :=
  (((strain_cont M).comp continuous_coe).norm.pow _).div scale_cont (fun z => (scale_pos z).ne')

theorem crossRow : (topRow M * conj (botRow M)).im = M.det * cm.im := by
  simp [topRow,botRow,Matrix.det_fin_two]
  ring

theorem S_sub_R : S M v - R M v = M.det := by
  rw [S,R, ← sub_div, div_eq_iff (scale_pos _).ne',
    scale, ← mul_assoc, mul_left_comm (M.det : ℝ), ← crossRow]
  simp [Complex.sq_norm, Complex.normSq_apply, strain]
  ring

theorem S_cont : Continuous (S M) := by
  have e v := sub_eq_iff_eq_add.mp (S_sub_R M v)
  rw [funext e]
  exact continuous_const.add (R_cont M)

theorem Q_cont : Continuous (Q M) := (R_cont M).add (S_cont M)

theorem Q_eq : Q M v = 2 * R M v + M.det := by
  rw [Q, ← S_sub_R M v]; ring

theorem det_abs_le : |(M.det : ℝ)| ≤ Q M v := by
  rw [← S_sub_R M v,Q]
  apply abs_le.mpr
  constructor <;> linarith [R_nn M v,S_nn M v]

theorem Q_form :
    Q M v * scale v =
      2 * (‖strain M v.re‖^2 + v.im^2 * ‖botRow M‖^2) := by
  rw [Q,R,S, ← add_div, div_mul_cancel₀ _ (scale_pos _).ne']
  simp [Complex.sq_norm, Complex.normSq_apply, strain]
  ring

theorem bot_bound : v.im^2 * ‖botRow M‖^2 ≤ Q M v * scale v := by
  rw [Q_form]
  linarith [sq_nonneg ‖strain M v.re‖,
    mul_nonneg (sq_nonneg v.im) (sq_nonneg ‖botRow M‖)]

theorem strain_bound : ‖strain M v‖^2 ≤ Q M v * scale v :=
  (div_le_iff₀ (scale_pos _)).mp (R_le M v)

variable {M} in
theorem Q_ge_one (h : Odd M.det) : 1 ≤ Q M v := by
  apply le_trans _ (det_abs_le ..)
  have : 1 ≤ |M.det| := Int.add_one_le_iff.mpr
    (abs_pos.mpr (by obtain ⟨k,h⟩ := h; omega))
  exact_mod_cast this

theorem y_diff : (v : ℂ) - conj (v : ℂ) = 2*ii*v.im := by
  rw [Complex.sub_conj,coe_im]
  push_cast
  ring

theorem strain_diff :
    strain M (conj (v : ℂ)) - strain M v = 2*ii*v.im * botRow M := by
  rw [← y_diff]; unfold strain; ring

theorem R_zero : R M v = 0 ↔ strain M v = 0 := by
  simp [R,(scale_pos v).ne']

def notch := min cm.im 1
theorem notch_pos : 0 < notch := lt_min cm.im_pos zero_lt_one

variable {M} in
theorem notch_bot (h : M.det ≠ 0) : notch ≤ ‖botRow M‖ := by
  have unit {a : ℤ} (ha : a ≠ 0) : (1:ℝ) ≤ |(a : ℝ)| := by
    exact_mod_cast (Int.add_one_le_iff.mpr (abs_pos.mpr ha) : 1 ≤ |a|)
  by_cases hc : M 1 0 = 0
  · have d : M 1 1 ≠ 0 := fun e => h (by simp [Matrix.det_fin_two,hc,e])
    apply (min_le_right ..).trans
    simpa [botRow,hc] using unit d
  · refine (min_le_left ..).trans (le_trans ?_ (Complex.abs_im_le_norm _))
    simpa [botRow,abs_mul,abs_of_pos cm.im_pos] using
      le_mul_of_one_le_left cm.im_pos.le (unit hc)

variable {M} in
theorem bot_ne (h : M.det ≠ 0) : botRow M ≠ 0 :=
  norm_pos_iff.mp (notch_pos.trans_le (notch_bot h))

def margin := 4 * cm.im / notch^2

variable {M} in
theorem high (h : M.det ≠ 0) : v.im ≤ margin * Q M v := by
  apply (mul_le_mul_iff_left₀ v.im_pos).mp
  rw [margin, div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (pow_pos notch_pos _)]
  calc
    _ ≤ v.im^2 * ‖botRow M‖^2 := by
      rw [sq v.im]
      have := notch_pos
      gcongr
      exact notch_bot h
    _ ≤ _ := (bot_bound M v).trans (by unfold scale; exact le_of_eq (by ring))

theorem margin_pos : 0 < margin := div_pos
  (mul_pos (by norm_num) cm.im_pos) (pow_pos notch_pos _)

/-! ## Left invariance -/

variable (γ : SL(2,ℤ))

def roll (γ : SL(2,ℤ)) (M : Mat) : Mat := γ.val * M

theorem det_roll : (roll γ M).det = M.det := by
  simp [roll]

theorem roll_left : roll γ⁻¹ (roll γ M) = M := by
  rw [roll,roll,← mul_assoc]
  change (γ⁻¹ * γ).val * M = M
  rw [inv_mul_cancel]
  exact one_mul _

theorem roll_right : roll γ (roll γ⁻¹ M) = M := by
  simpa using roll_left M γ⁻¹

theorem roll_top : topRow (roll γ M) = γ 0 0 * topRow M + γ 0 1 * botRow M := by
  simp [topRow,botRow,roll,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem roll_bot : botRow (roll γ M) = γ 1 0 * topRow M + γ 1 1 * botRow M := by
  simp [topRow,botRow,roll,Matrix.mul_apply,Fin.sum_univ_two]
  ring

open Auto in
theorem roll_strain :
    strain (roll γ M) (γ • v : ℍ) * factor γ v = strain M v := by
  have d := γ.property
  rw [Matrix.det_fin_two] at d
  have h : (γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by exact_mod_cast d
  have f : γ 0 0 * (v : ℂ) + γ 0 1 = ((γ • v : ℍ) : ℂ) * factor γ v := by
    have k := moeb_mul (GQ.int γ) v
    rw [GQ.real_int] at k
    rw [factor_eq]
    simpa using! k
  rw [strain, sub_mul, mul_right_comm _ (botRow _), ← f, roll_top,roll_bot,factor_eq,strain]
  linear_combination (topRow M - (v : ℂ) * botRow M) * h

theorem roll_R : R (roll γ M) (γ • v) = R M v := by
  have i : (γ • v).im = v.im / ‖factor γ v‖^2 := by
    rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
    rfl
  rw [R,R,scale,i, ← mul_div_assoc, div_div_eq_mul_div,
    ← mul_pow, ← norm_mul,roll_strain]
  rfl

theorem roll_Q : Q (roll γ M) (γ • v) = Q M v := by
  rw [Q_eq,Q_eq,det_roll,roll_R]

variable {M} in
theorem high_roll (h : M.det ≠ 0) : v.im ≤ margin * Q M (γ • v) := by
  have k := high (M := roll γ⁻¹ M) v (by rwa [det_roll])
  rwa [← roll_Q _ _ γ, roll_right] at k

variable {M γ}

theorem roll_level (hg : γ ∈ grp) (h : level M) : level (roll γ M) := by
  have : (32 : ℤ) ∣ γ 1 0 := gamma0_iff.mp hg
  rw [level,roll,Matrix.mul_apply,Fin.sum_univ_two]
  exact dvd_add (dvd_mul_of_dvd_left this _) (dvd_mul_of_dvd_right h _)

theorem roll_live (hg : γ ∈ grp) (h : live M) : live (roll γ M) :=
  ⟨roll_level hg h.1, by rw [det_roll]; exact h.2⟩

def rollRack (hg : γ ∈ grp) : Equiv.Perm Rack where
  toFun M := ⟨_,roll_level hg M.2⟩
  invFun M := ⟨_,roll_level (grp.inv_mem hg) M.2⟩
  left_inv _ := Subtype.ext (roll_left ..)
  right_inv _ := Subtype.ext (roll_right ..)

def rollWire (hg : γ ∈ grp) : Equiv.Perm Wire where
  toFun M := ⟨_,roll_live hg M.2⟩
  invFun M := ⟨_,roll_live (grp.inv_mem hg) M.2⟩
  left_inv _ := Subtype.ext (roll_left ..)
  right_inv _ := Subtype.ext (roll_right ..)

variable {v} in
theorem pole_shape (h : R M v = 0) (w : ℍ) :
    R M w = (M.det : ℝ) * ‖(w : ℂ) - v‖^2 / (4*v.im*w.im) := by
  have e := (R_zero ..).mp h
  have t (z : ℂ) : strain M z = -(z - v)*botRow M := by
    rw [strain, sub_eq_zero] at e
    rw [strain,e]
    ring
  have d := strain_diff M v
  rw [e,sub_zero] at d
  rw [R,t,norm_mul,norm_neg, ← S_sub_R M v, h, sub_zero,S,d]
  simp only [norm_mul,Complex.norm_I,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos v.im_pos,scale]
  have hv := v.im_pos
  have hy := cm.im_pos
  have hw := w.im_pos
  field_simp
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine
