module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Frame

/-!
# One lattice atom and its derivatives
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Asymptotics Set MeasureTheory UpperHalfPlane
open CongruenceSubgroup
open scoped Topology ComplexConjugate ModularForm MatrixGroups Manifold Real
local notation "ii" => Complex.I

variable (M : Mat) (v : ℍ)

def back (M : Mat) (v : ℍ) := strain M (conj (v : ℂ))

def spin (M : Mat) (v : ℍ) : ℂ :=
  back M v * conj (strain M v) / scale v

theorem R_div :
    (R M v : ℂ) = strain M v * conj (strain M v) / scale v := by
  rw [R, Complex.sq_norm, Complex.mul_conj, Complex.ofReal_div]

theorem S_div :
    (S M v : ℂ) = back M v * conj (back M v) / scale v := by
  rw [S,back, Complex.sq_norm, Complex.mul_conj, Complex.ofReal_div]

theorem spin_conj :
    spin M v * conj (spin M v) = R M v * (S M v : ℂ) := by
  rw [spin,R_div,S_div,map_div₀,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

theorem spin_norm : ‖spin M v‖ ≤ Q M v := by
  apply le_of_sq_le_sq _ (Q_nn ..)
  rw [Complex.sq_norm]
  have e : Complex.normSq (spin M v) = R M v * S M v :=
    Complex.ofReal_injective (by rw [← Complex.mul_conj,spin_conj,Complex.ofReal_mul])
  rw [e,sq]
  exact mul_le_mul (R_le ..) (S_le ..) (S_nn ..) (Q_nn ..)

theorem scaleC_ne : (scale v : ℂ) ≠ 0 := by exact_mod_cast (scale_pos v).ne'

theorem spin_cont : Continuous (spin M) := by
  refine Continuous.div ?_ (Complex.continuous_ofReal.comp scale_cont) scaleC_ne
  exact ((strain_cont M).comp continuous_coe.star).mul ((strain_cont M).comp continuous_coe).star

private theorem front_write : Writes (fun w => strain M w) v
    ((strain M v - back M v) / v.im) 0 := by
  refine ((Writes.const _ v).sub ((Writes.coe v).mul (Writes.const _ v))).adjust ?_ (by ring)
  rw [back, ← neg_sub (strain M (conj (v : ℂ))), strain_diff,eq_div_iff (im_c_ne _)]
  ring

private theorem back_write : Writes (back M) v 0 ((back M v - strain M v) / v.im) := by
  refine ((Writes.const _ v).sub ((Writes.coe v).cnj.mul (Writes.const _ v))).adjust ?_ ?_
  · simp
  · rw [back,strain_diff,eq_div_iff (im_c_ne _),map_mul,map_ofNat,Complex.conj_I]; ring

private theorem scale_write : Writes (fun w => (scale w : ℂ)) v
    (scale v / (v.im : ℂ)) (scale v / (v.im : ℂ)) := by
  unfold scale
  push_cast
  rw [mul_div_cancel_right₀ _ (im_c_ne _)]
  simpa only [mul_one] using (Writes.im v).const_mul (4 * cm.im)

theorem R_write :
    Writes (fun w => (R M w : ℂ)) v
      (-spin M v / v.im) (-conj (spin M v) / v.im) := by
  rw [funext (R_div M)]
  have hv := im_c_ne v
  have hc := scaleC_ne v
  refine (((front_write M v).mul (front_write M v).cnj).div (scale_write v) hc).adjust ?_ ?_
  all_goals
    unfold spin
    simp only [map_zero,map_mul,map_sub,map_div₀,Complex.conj_ofReal,starRingEnd_self_apply]
    field_simp
    ring

theorem spin_write :
    Writes (spin M) v (-spin M v / v.im) ((spin M v - Q M v) / v.im) := by
  have hv := im_c_ne v
  have hc := scaleC_ne v
  rw [Q,Complex.ofReal_add,R_div,S_div]
  refine (((back_write M v).mul (front_write M v).cnj).div (scale_write v) hc).adjust ?_ ?_
  all_goals
    unfold spin
    simp only [map_zero,map_sub,map_div₀,Complex.conj_ofReal]
    field_simp
    ring

def beat (x : ℂ) : ℂ := Complex.exp (2*π*ii*x)

theorem beat_cont : Continuous beat := by unfold beat; fun_prop

theorem beat_add (x y : ℂ) : beat (x+y) = beat x * beat y := by
  rw [beat,mul_add,Complex.exp_add]; rfl

theorem norm_beat (x : ℂ) : ‖beat x‖ = Real.exp (-2*π*x.im) := by
  simp [beat,Complex.norm_exp]

def quad : ℂ := 4 * π

theorem beat_write {f : ℍ → ℂ} {d b : ℂ} (h : Writes f v (2*ii*d) (2*ii*b)) :
    Writes (fun w => beat (f w)) v (-quad*d * beat (f v)) (-quad*b * beat (f v)) := by
  have e (a : ℂ) : 2*π*ii*(2*ii*a) = -quad*a := by
    unfold quad
    linear_combination 4 * π * a * Complex.I_sq
  refine (h.const_mul _).exp.adjust ?_ ?_
  all_goals rw [e,mul_comm]; rfl

def phase (M : Mat) (v z : ℍ) : ℂ :=
  S M v * (z : ℂ) - R M v * conj (z : ℂ)

variable (z : ℍ)

theorem phase_z :
    phase M v z = M.det * (z : ℂ) + 2*ii*z.im * R M v := by
  rw [phase, ← y_diff z, sub_eq_iff_eq_add.mp (S_sub_R M v)]
  rw [Complex.ofReal_add,Complex.ofReal_intCast]
  ring

theorem phase_re : (phase M v z).re = M.det * z.re := by
  simp [phase_z]

theorem phase_im : (phase M v z).im = Q M v * z.im := by
  simp [phase,Q]
  ring

theorem beat_z :
    Writes (fun w => beat (phase M v w)) z
      (-quad * S M v * beat (phase M v z))
      (-quad * R M v * beat (phase M v z)) := by
  apply beat_write
  refine (((Writes.coe z).const_mul _).sub
    ((Writes.coe z).cnj.const_mul _)).adjust ?_ ?_
  · rw [map_zero]; ring
  · rw [map_mul,map_ofNat,Complex.conj_I]; ring

def wind (M : Mat) (v : ℍ) (t : ℂ) : ℂ := (quad*t) * (spin M v / v.im)
def gust (M : Mat) (v : ℍ) (t : ℂ) : ℂ := (quad*t) * (conj (spin M v) / v.im)

theorem beat_v :
    Writes (fun w => beat (phase M w z)) v
      (wind M v z.im * beat (phase M v z))
      (gust M v z.im * beat (phase M v z)) := by
  have p : Writes (fun w => phase M w z) v
      (2*ii*(-(z.im : ℂ)*(spin M v / v.im)))
      (2*ii*(-(z.im : ℂ)*(conj (spin M v) / v.im))) := by
    simp only [phase_z]
    refine ((Writes.const _ _).add ((R_write M v).const_mul _)).adjust ?_ ?_ <;> ring
  refine (beat_write v p).adjust ?_ ?_
  · unfold wind; ring
  · unfold gust; ring

theorem wind_write (t : ℂ) :
    Writes (fun w => wind M w t) v
      (-2 * wind M v t / v.im)
      (-(quad*t) * Q M v / (v.im : ℂ)^2) := by
  have hv := im_c_ne v
  unfold wind
  refine (((spin_write M v).div (Writes.im v) hv).const_mul _).adjust ?_ ?_
    <;> field_simp <;> ring

inductive Part
  | tone | vD | vB | zD | zB | vDD | vBD | zDD | zBD

def pulse (M : Mat) (v : ℍ) (t : ℂ) : ℂ :=
  quad * ((quad*t) * (R M v * (S M v : ℂ)) - Q M v)

def coeff (M : Mat) (v : ℍ) (t : ℂ) : Part → ℂ
  | .tone => t
  | .vD => t * wind M v t
  | .vB => t * gust M v t
  | .zD => 1 - quad * S M v * t
  | .zB => 1 - quad * R M v * t
  | .vDD => t * (wind M v t * wind M v t - 2 * wind M v t / v.im)
  | .vBD => t^2 / (v.im : ℂ)^2 * pulse M v t
  | .zDD => -(quad * S M v) * (2 - quad * S M v * t)
  | .zBD => pulse M v t

def atom (j : Part) (M : Mat) (v z : ℍ) : ℂ :=
  coeff M v z.im j * beat (phase M v z)

theorem atom_v :
    Writes (fun w => atom .tone M w z) v (atom .vD M v z) (atom .vB M v z) := by
  simp only [atom,coeff,mul_assoc]
  exact (beat_v M v z).const_mul _

theorem atom_z :
    Writes (atom .tone M v) z (atom .zD M v z) (atom .zB M v z) := by
  refine ((Writes.im z).mul (beat_z M v z)).adjust ?_ ?_
  all_goals rw [atom,coeff]; ring

theorem atom_vv :
    Writes (fun w => atom .vD M w z) v (atom .vDD M v z) (atom .vBD M v z) := by
  refine (((wind_write M v z.im).const_mul _).mul (beat_v M v z)).adjust ?_ ?_
  · rw [atom,coeff]
    ring
  · rw [atom,coeff,pulse,← spin_conj]
    unfold wind gust
    ring

theorem atom_zz :
    Writes (atom .zD M v) z (atom .zDD M v z) (atom .zBD M v z) := by
  refine (((Writes.const _ _).sub ((Writes.im z).const_mul _)).mul
    (beat_z M v z)).adjust ?_ ?_
  · rw [atom,coeff]
    ring
  · rw [atom,coeff,pulse,Q,Complex.ofReal_add]
    ring

theorem atom_lap :
    (v.im : ℂ)^2 * atom .vBD M v z = (z.im : ℂ)^2 * atom .zBD M v z := by
  rw [atom,coeff,← mul_assoc,← mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero _ (im_c_ne v)),mul_assoc]
  rfl

theorem coeff_ct (j : Part) : Continuous (fun t => coeff M v t j) := by
  cases j <;> simp only [coeff,wind,gust,pulse] <;> fun_prop

theorem atom_ct (j : Part) : Continuous (atom j M v) :=
  ((coeff_ct M v j).comp (Complex.continuous_ofReal.comp continuous_im)).mul
    (beat_cont.comp ((continuous_const.mul continuous_coe).sub
      (continuous_const.mul continuous_coe.star)))

theorem atom_norm (j : Part) :
    ‖atom j M v z‖ = ‖coeff M v z.im j‖ * Real.exp (-2*π*(Q M v*z.im)) := by
  rw [atom,norm_mul,norm_beat,phase_im]

theorem atom_roll (γ : SL(2,ℤ)) :
    atom .tone (roll γ M) (γ • v) z = atom .tone M v z := by
  rw [atom,atom,coeff,coeff,phase_z,phase_z,det_roll,roll_R]

theorem beat_int (k : ℤ) : beat k = 1 := by
  rw [beat,mul_comm,Complex.exp_int_mul_two_pi_mul_I]

theorem beat_add_int (x : ℂ) (k : ℤ) : beat (x+k) = beat x := by
  rw [beat_add,beat_int,mul_one]

theorem beat_nat (k : ℕ) (x : ℂ) : beat (k*x) = beat x ^ k := by
  rw [beat,mul_left_comm,Complex.exp_nat_mul]; rfl

theorem beat_neg (x : ℂ) : beat (-x) = (beat x)⁻¹ := by
  rw [beat,mul_neg,Complex.exp_neg]; rfl

theorem echo_beat (m : ℕ) (w : ℍ) : echo m w = beat (-(m * (w : ℂ))) := by
  rw [beat_neg,beat_nat]
  simp [echo,Function.Periodic.qParam,beat]

theorem beat_i (x : ℝ) : beat (ii*x) = (Real.exp (-2*π*x) : ℂ) := by
  rw [beat, Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination 2*π*x * Complex.I_sq

/-- Width-one integral of a nonzero frequency. -/
theorem wave_zero {k : ℤ} (hk : k ≠ 0) (c : ℂ) :
    (∫ x in left..right, beat (k*(x : ℂ) + c)) = 0 := by
  let b (x : ℝ) := beat (k*(x : ℂ)+c)
  have e : b right = b left := by
    unfold b
    rw [show right = left+1 by norm_num [left,right],
        Complex.ofReal_add,Complex.ofReal_one,mul_add,mul_one,add_right_comm,beat_add_int]

  have d x : HasDerivAt b (b x * (2*π*ii*k)) x := by
    simpa [b,beat] using
      ((((hasDerivAt_id' x).ofReal_comp.const_mul (k : ℂ)).add_const c).const_mul (2*π*ii)).cexp
  have ct : Continuous b := continuous_iff_continuousAt.mpr (fun x => (d x).continuousAt)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := left) (b := right)
    (fun x _ => d x) ((ct.mul continuous_const).intervalIntegrable ..)
  rw [e,sub_self,intervalIntegral.integral_mul_const,mul_eq_zero] at h
  exact h.resolve_right (by simp [hk,Real.pi_ne_zero])

variable {t : ℝ}

def reply (j : Part) (M : Mat) (v : ℍ) (t : ℝ) : ℂ :=
  coeff M v t j * (Real.exp (-2*π*(2*R M v*t)) : ℂ)

theorem reply_band (j : Part) (m : ℕ) (ht : 0 < t) :
    band t (fun z => echo m z * atom j M v z) =
      if M.det = m then reply j M v t else 0 := by
  let k := M.det - (m : ℤ)
  let c := ii * ((k : ℂ) * t + ↑(2*R M v*t : ℝ))
  have e x : echo m (pt x t) * atom j M v (pt x t) =
      coeff M v t j * beat (k*(x : ℂ)+c) := by
    rw [echo_beat,atom,mul_left_comm, ← beat_add,phase_z,pt_im _ ht,coe_pt _ ht]
    congr 2
    unfold c k
    simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,Int.cast_sub,Int.cast_natCast]
    ring
  unfold band
  simp only [e]
  split_ifs with h
  · have hk : k = 0 := sub_eq_zero.mpr h
    unfold c
    rw [hk]
    simp only [Int.cast_zero,zero_mul,zero_add,beat_i]
    norm_num [reply]
  · rw [intervalIntegral.integral_const_mul]
    exact mul_eq_zero_of_right _ (wave_zero (sub_ne_zero.mpr h) _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine
