module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Flow
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Force
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Physical collinear equations

Newtonian accelerations on interior pieces. Outer equations persist at
inner contacts. We differentiate the polar velocity in rotating
components and identify the resulting Cartesian accelerations using
`H_force`, `K_force` from `Wedge.Force`; extend the outer acceleration
identity by continuity.

The `Track` wrapper here and later abbreviates data for following the
whole orbit at physical scale.
-/

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge
open Real Filter Set
open scoped Topology
variable {m : Wedge} {D : Wall} {ρ : ℝ} {z : State} {t : ℝ}

/-! ## Coordinates at a state -/

lemma Valid.ang_mem (hz : m.Valid z) (D : Wall) : m.ang D z.theta ∈ Icc 0 m.alpha :=
  m.ang_mem_Icc D hz.theta_mem

lemma Valid.ang_pos (hz : m.Valid z) (hd : ¬ m.Contact D z) :
    0 < m.ang D z.theta :=
  lt_of_le_of_ne (hz.ang_mem D).1 (Ne.symm hd)

lemma Valid.ang_lt (hz : m.Valid z) (hd : ¬ m.Contact D.other z) :
    m.ang D z.theta < m.alpha :=
  sub_pos.mp (m.ang_other D z.theta ▸ hz.ang_pos hd)

lemma Valid.sin_pos (hz : m.Valid z) (hd : ¬ m.Contact D z) :
    0 < sin (m.ang D z.theta) :=
  hz.pos.sin_pos' ⟨hz.ang_pos hd, (hz.ang_mem D).2⟩

lemma Valid.cos_pos (hz : m.Valid z) (D : Wall) : 0 < cos (m.ang D z.theta) :=
  hz.pos.cos_pos (hz.ang_mem D)

lemma Valid.reg_mul_w (hz : m.Valid z) : m.reg z.theta * m.w z = z.n := by
  rcases hz.interior_or_contact with hi | ⟨D, hd⟩
  · exact hi.reg_mul_w hz.pos
  · rw [hd.reg_eq, zero_mul, hz.n_eq_zero hd]

lemma Valid.rate_mul_w (hz : m.Valid z) : m.rate z * m.w z = z.slow * z.n := by
  rw [rate, mul_assoc, hz.reg_mul_w]

lemma Valid.x_pos (hz : m.Valid z) (hρ : 0 < ρ) (D : Wall) :
    0 < m.x D ρ z :=
  mul_pos (pow_pos hρ _) (hz.cos_pos D)

lemma Valid.y_nonneg (hz : m.Valid z) (ρ : ℝ) (D : Wall) :
    0 ≤ m.y D ρ z :=
  mul_nonneg (sq_nonneg _) (hz.pos.sin_nonneg (hz.ang_mem D))

lemma Valid.y_pos (hz : m.Valid z) (hρ : 0 < ρ) (hd : ¬ m.Contact D z) :
    0 < m.y D ρ z :=
  mul_pos (pow_pos hρ _) (hz.sin_pos hd)

lemma Contact.y_eq (hd : m.Contact D z) (ρ : ℝ) : m.y D ρ z = 0 := by
  unfold Contact at hd
  rw [y, hd, sin_zero, mul_zero]

lemma Contact.x_eq (hd : m.Contact D z) (ρ : ℝ) : m.x D ρ z = ρ^2 := by
  unfold Contact at hd
  rw [x, hd, cos_zero, mul_one]

lemma Valid.x'_contact (hz : m.Valid z) (hd : m.Contact D z) (ρ : ℝ) :
    m.x' D ρ z = m.bStar / ρ * z.v := by
  have hn := hz.n_eq_zero hd
  unfold Contact at hd
  rw [x', hd, cos_zero, hn, mul_zero, zero_div, mul_one, sub_zero]

lemma Valid.x'_eq (hz : m.Valid z) (hd : ¬ m.Contact D.other z) (ρ : ℝ) :
    m.x' D ρ z = m.bStar / ρ *
      (z.v * cos (m.ang D z.theta) - D.sgn * m.w z * sin (m.ang D z.theta)) := by
  rw [x', ← hz.reg_mul_w, m.reg_eq D]
  est [hz.sin_pos hd]

/-- Polar components; at the opposite contact only a formal identity
(the transverse velocity does not extend there). -/
lemma Valid.x'_polar (hz : m.Valid z) (D : Wall) (ρ : ℝ) :
    m.x' D ρ z = m.bStar / ρ *
      (z.v * cos (m.ang D z.theta) - D.sgn * m.w z * sin (m.ang D z.theta)) := by
  by_cases hd : m.Contact D.other z
  · rw [x', w, hz.n_eq_zero hd, zero_div, mul_zero, zero_div, zero_mul]
  exact hz.x'_eq hd ρ

lemma y_div_x (m : Wedge) (D : Wall) (z : State) (hρ : 0 < ρ) :
    m.y D ρ z / m.x D ρ z = tan (m.ang D z.theta) := by
  rw [y, x, mul_div_mul_left _ _ (ne_of_gt (pow_pos hρ _)), tan_eq_sin_div_cos]

private lemma polar_sq (v w θ b : ℝ) (D : Wall) :
    (b * (v * cos θ - D.sgn * w * sin θ))^2 +
      (b * (v * sin θ + D.sgn * w * cos θ))^2 = b^2 * (v^2 + w^2) := by
  rw [mul_pow, mul_pow b, ← mul_add]
  apply congrArg (b^2 * ·)
  linear_combination (v^2 + (D.sgn*w)^2) * sin_sq_add_cos_sq θ + w^2 * D.sgn_sq

lemma Valid.kinetic (hz : m.Valid z) (hi : m.Interior z) (D : Wall) (hρ : 0 < ρ) :
    ((m.x' D ρ z)^2 + (m.y' D ρ z)^2) / 2 = (z.q + m.V z.theta) / ρ^2 := by
  rw [hz.x'_polar, y', polar_sq, hz.energy hi, div_pow, hz.pos.bStar_sq]
  have hs := hz.pos.star_pos
  field_simp
  ring

open Ambient

private lemma anaρ (m : Wedge) (ρ : ℝ) (z : State) :
    AnalyticAt ℝ (fun p : Wedge × ℝ × State => p.2.1) (m, ρ, z) :=
  lift_right m analyticAt_fst

private lemma Pos.anaAng (hm : m.Pos) (D : Wall) (ρ : ℝ) (z : State) :
    AnalyticAt ℝ (fun p : Wedge × ℝ × State => p.1.ang D p.2.2.theta) (m, ρ, z) :=
  (hm.analyticAt_ang D _).comp_of_eq
    (analyticAt_fst.prod (lift_right m (lift_right ρ z.analyticAt_theta))) rfl

private lemma Pos.anaSpeed (hm : m.Pos) (hρ : 0 < ρ) (z : State) :
    AnalyticAt ℝ (fun p : Wedge × ℝ × State => p.1.bStar / p.2.1) (m, ρ, z) :=
  (lift_left _ hm.analyticAt_bStar).div (anaρ m ρ z) hρ.ne'

lemma Pos.analyticAt_x (hm : m.Pos) (D : Wall) (ρ : ℝ) (z : State) :
    AnalyticAt ℝ (fun p : Wedge × ℝ × State => p.1.x D p.2.1 p.2.2) (m, ρ, z) :=
  ((anaρ m ρ z).pow 2).mul (Real.analyticAt_cos.comp (hm.anaAng D ρ z))

lemma Pos.analyticAt_y (hm : m.Pos) (D : Wall) (ρ : ℝ) (z : State) :
    AnalyticAt ℝ (fun p : Wedge × ℝ × State => p.1.y D p.2.1 p.2.2) (m, ρ, z) :=
  ((anaρ m ρ z).pow 2).mul (Real.analyticAt_sin.comp (hm.anaAng D ρ z))

lemma Valid.analyticAt_x' (hz : m.Valid z) (hρ : 0 < ρ) (hd : ¬ m.Contact D.other z) :
    AnalyticAt ℝ (fun p : Wedge × ℝ × State => p.1.x' D p.2.1 p.2.2) (m, ρ, z) := by
  have hv := lift_right m (lift_right ρ z.analyticAt_v)
  have hn := lift_right m (lift_right ρ z.analyticAt_n)
  have hc := Real.analyticAt_cos.comp (hz.pos.anaAng D ρ z)
  have hs := Real.analyticAt_sin.comp (hz.pos.anaAng D.other ρ z)
  exact (hz.pos.anaSpeed hρ z).mul ((hv.mul hc).sub
    ((analyticAt_const.mul hn).div hs (hz.sin_pos hd).ne'))

lemma Valid.analyticAt_y' (hz : m.Valid z) (hρ : 0 < ρ) (D : Wall) (hi : m.Interior z) :
    AnalyticAt ℝ (fun p : Wedge × ℝ × State => p.1.y' D p.2.1 p.2.2) (m, ρ, z) := by
  have hv := lift_right m (lift_right ρ z.analyticAt_v)
  have hc := Real.analyticAt_cos.comp (hz.pos.anaAng D ρ z)
  have hs := Real.analyticAt_sin.comp (hz.pos.anaAng D ρ z)
  have hw : AnalyticAt ℝ (fun p : Wedge × ℝ × State => p.1.w p.2.2) (m, ρ, z) :=
    (hz.pos.analyticAt_w hi).comp_of_eq (analyticAt_fst.prod (lift_right m analyticAt_snd)) rfl
  exact (hz.pos.anaSpeed hρ z).mul ((hv.mul hs).add ((analyticAt_const.mul hw).mul hc))

/-! ## Along the flow -/

lemma Valid.clock_add (hz : m.Valid z) (ρ s t : ℝ) :
    m.clock ρ z (s + t) = m.clock ρ z s + m.clock (ρ * m.R z s) (m.flow z s) t := by
  unfold clock
  rw [hz.T_add, mul_pow, mul_add, mul_assoc]

lemma Valid.X_add (hz : m.Valid z) (D : Wall) (ρ s t : ℝ) :
    m.X D ρ z (s + t) = m.X D (ρ * m.R z s) (m.flow z s) t := by
  unfold X
  rw [hz.R_add, hz.flow_add, mul_assoc]

lemma Valid.Y_add (hz : m.Valid z) (D : Wall) (ρ s t : ℝ) :
    m.Y D ρ z (s + t) = m.Y D (ρ * m.R z s) (m.flow z s) t := by
  unfold Y
  rw [hz.R_add, hz.flow_add, mul_assoc]

lemma Valid.X'_add (hz : m.Valid z) (D : Wall) (ρ s t : ℝ) :
    m.X' D ρ z (s + t) = m.X' D (ρ * m.R z s) (m.flow z s) t := by
  unfold X'
  rw [hz.R_add, hz.flow_add, mul_assoc]

lemma Valid.Y'_add (hz : m.Valid z) (D : Wall) (ρ s t : ℝ) :
    m.Y' D ρ z (s + t) = m.Y' D (ρ * m.R z s) (m.flow z s) t := by
  unfold Y'
  rw [hz.R_add, hz.flow_add, mul_assoc]

lemma Valid.strictMono_clock (hz : m.Valid z) (hρ : 0 < ρ) :
    StrictMono (m.clock ρ z) :=
  fun _ _ h => mul_lt_mul_of_pos_left (hz.strictMono_T h) (pow_pos hρ _)

lemma Valid.clock'_nonneg (hz : m.Valid z) (hρ : 0 < ρ) (t : ℝ) :
    0 ≤ m.clock' ρ z t :=
  div_nonneg (mul_nonneg (hz.flow t).rate_nonneg
    (pow_nonneg (mul_pos hρ (m.R_pos z t)).le _)) hz.pos.bStar_pos.le

lemma Valid.clock'_pos (hz : m.Valid z) (hρ : 0 < ρ) (hi : m.Interior (m.flow z t)) :
    0 < m.clock' ρ z t :=
  div_pos (mul_pos ((hz.flow t).rate_pos hi)
    (pow_pos (mul_pos hρ (m.R_pos z t)) _)) hz.pos.bStar_pos

lemma Valid.X_pos (hz : m.Valid z) (hρ : 0 < ρ) (D : Wall) (t : ℝ) :
    0 < m.X D ρ z t :=
  (hz.flow t).x_pos (mul_pos hρ (m.R_pos z t)) D

lemma Valid.Y_pos (hz : m.Valid z) (hρ : 0 < ρ) (hd : ¬ m.Contact D (m.flow z t)) :
    0 < m.Y D ρ z t :=
  (hz.flow t).y_pos (mul_pos hρ (m.R_pos z t)) hd

lemma Valid.energy_V (hz : m.Valid z) (hρ : 0 < ρ) (D : Wall)
    (hi : m.Interior (m.flow z t)) :
    ((m.X' D ρ z t)^2 + (m.Y' D ρ z t)^2) / 2 =
      z.q / ρ^2 + m.V (m.flow z t).theta / (ρ * m.R z t)^2 := by
  rw [X', Y', (hz.flow t).kinetic hi D (mul_pos hρ (m.R_pos z t)), hz.q_flow, add_div]
  rw [mul_pow, mul_div_mul_right _ _ (pow_ne_zero _ (m.R_pos z t).ne')]

lemma Y_div_X (m : Wedge) (D : Wall) (z : State) (hρ : 0 < ρ) (t : ℝ) :
    m.Y D ρ z t / m.X D ρ z t = tan (m.ang D (m.flow z t).theta) :=
  m.y_div_x D _ (mul_pos hρ (m.R_pos z t))

lemma Valid.Y_div_X_mem (hz : m.Valid z) (hρ : 0 < ρ)
    (hd : ¬ m.Contact D.other (m.flow z t)) :
    m.Y D ρ z t / m.X D ρ z t ∈ Ico 0 (tan m.alpha) := by
  rw [Y_div_X _ _ _ hρ]
  exact hz.pos.tan_mem_Ico ⟨((hz.flow t).ang_mem D).1, (hz.flow t).ang_lt hd⟩

lemma Valid.energy_XY (hz : m.Valid z) (hρ : 0 < ρ) (D : Wall)
    (hi : m.Interior (m.flow z t)) :
    ((m.X' D ρ z t)^2 + (m.Y' D ρ z t)^2) / 2 =
      z.q / ρ^2 + m.K0 D / m.Y D ρ z t +
      m.F D (m.Y D ρ z t / m.X D ρ z t) / m.X D ρ z t := by
  rw [hz.energy_V hρ D hi, hz.pos.V_eq_F D hi, Y_div_X _ _ _ hρ, Y, X, y, x,
    add_assoc, add_div, div_div, div_div, mul_comm (sin _), mul_comm (cos _)]

lemma Valid.hasDerivAt_clock (hz : m.Valid z) (ρ t : ℝ) :
    HasDerivAt (m.clock ρ z) (m.clock' ρ z t) t := by
  refine ((hz.hasDerivAt_T t).const_mul (ρ^3)).congr_deriv ?_
  unfold clock'
  ring

/-! ## Scaled trajectories -/

/-- Initial data for a trajectory, including choice of scale. -/
structure Track (m : Wedge) where
  z : State
  ρ : ℝ
  hz : m.Valid z
  hρ : 0 < ρ

namespace Track
variable (a : Track m)

@[expose] noncomputable section

abbrev Z : ℝ → State := m.flow a.z
abbrev X (D : Wall) := m.X D a.ρ a.z
abbrev Y (D : Wall) := m.Y D a.ρ a.z
abbrev X' (D : Wall) := m.X' D a.ρ a.z
abbrev Y' (D : Wall) := m.Y' D a.ρ a.z
abbrev τ := m.clock a.ρ a.z
abbrev τ' := m.clock' a.ρ a.z
abbrev φ (D : Wall) (t : ℝ) := m.ang D (a.Z t).theta

/-- Energy. -/
def h := a.z.q / a.ρ^2

/-- Square root of mass radius. -/
def R (t : ℝ) := a.ρ * m.R a.z t

/-- Radial velocity. -/
def P (t : ℝ) := m.bStar / a.R t * (a.Z t).v

/-- Angular velocity component (interior). -/
def J (D : Wall) (t : ℝ) := m.bStar / a.R t * (D.sgn * m.w (a.Z t))

/-- Derivative of angle in regularized time. -/
def φ' (D : Wall) (t : ℝ) := m.rate (a.Z t) * (D.sgn * m.w (a.Z t))

end

include a in
lemma pos : m.Pos := a.hz.pos

lemma valid (t : ℝ) : m.Valid (a.Z t) := a.hz.flow t

lemma R_pos (t : ℝ) : 0 < a.R t := mul_pos a.hρ (m.R_pos a.z t)

lemma τ'_eq (t : ℝ) :
    a.τ' t = m.rate (a.Z t) * a.R t ^ 3 / m.bStar := rfl

lemma q_eq (t : ℝ) : (a.Z t).q = a.h * a.R t ^ 2 := by
  unfold Z h R
  rw [a.hz.q_flow]
  est [a.hρ]

lemma X_eq (D : Wall) (t : ℝ) : a.X D t = a.R t ^ 2 * cos (a.φ D t) := rfl

lemma Y_eq (D : Wall) (t : ℝ) : a.Y D t = a.R t ^ 2 * sin (a.φ D t) := rfl

lemma X_pos (D : Wall) (t : ℝ) : 0 < a.X D t := a.hz.X_pos a.hρ D t

lemma Y_pos (hd : ¬ m.Contact D (a.Z t)) : 0 < a.Y D t := a.hz.Y_pos a.hρ hd

lemma X'_eq (D : Wall) (t : ℝ) :
    a.X' D t = a.P t * cos (a.φ D t) - a.J D t * sin (a.φ D t) := by
  refine ((a.valid t).x'_polar D (a.R t)).trans ?_
  unfold P J φ
  ring

lemma Y'_eq (D : Wall) (t : ℝ) :
    a.Y' D t = a.P t * sin (a.φ D t) + a.J D t * cos (a.φ D t) := by
  change m.y' D (a.R t) (a.Z t) = _
  unfold y' P J φ
  ring

lemma ratio (D : Wall) (t : ℝ) : a.Y D t / a.X D t = tan (a.φ D t) :=
  m.Y_div_X D a.z a.hρ t

lemma dτ (t : ℝ) : HasDerivAt a.τ (a.τ' t) t := a.hz.hasDerivAt_clock a.ρ t

lemma strictMono : StrictMono a.τ := a.hz.strictMono_clock a.hρ

lemma τ'_nonneg (t : ℝ) : 0 ≤ a.τ' t := a.hz.clock'_nonneg a.hρ t

lemma τ'_pos (hi : m.Interior (a.Z t)) : 0 < a.τ' t := a.hz.clock'_pos a.hρ hi

lemma dR (t : ℝ) :
    HasDerivAt a.R (m.rate (a.Z t) * (a.Z t).v * a.R t / 2) t := by
  refine ((a.hz.hasDerivAt_R t).const_mul a.ρ).congr_deriv ?_
  unfold Z R
  ring

lemma radial (t : ℝ) : HasDerivAt (fun s => a.R s ^ 2) (a.τ' t * a.P t) t := by
  refine ((a.dR t).pow 2).congr_deriv ?_
  rw [τ'_eq, P]
  norm_num
  est [a.R_pos t, a.pos.bStar_pos]

lemma dφ (D : Wall) (t : ℝ) :
    HasDerivAt (a.φ D) (a.φ' D t) t := by
  rw [φ', mul_left_comm, (a.valid t).rate_mul_w]
  exact (m.hasDerivAt_ang D _).comp t (a.hz.hasDerivAt_theta t)

lemma angular (D : Wall) (t : ℝ) :
    a.R t ^ 2 * a.φ' D t = a.τ' t * a.J D t := by
  rw [φ', τ'_eq, J]
  est [a.R_pos t, a.pos.bStar_pos]

lemma dX (D : Wall) (t : ℝ) : HasDerivAt (a.X D) (a.τ' t * a.X' D t) t := by
  refine ((a.radial t).mul (a.dφ D t).cos).congr_deriv ?_
  rw [X'_eq]
  est [a.angular D t]

lemma dY (D : Wall) (t : ℝ) : HasDerivAt (a.Y D) (a.τ' t * a.Y' D t) t := by
  refine ((a.radial t).mul (a.dφ D t).sin).congr_deriv ?_
  rw [Y'_eq]
  est [a.angular D t]

private lemma dscale (t : ℝ) :
    HasDerivAt (fun s => m.bStar / a.R s)
      (-(m.bStar / a.R t * m.rate (a.Z t) * (a.Z t).v / 2)) t := by
  refine ((hasDerivAt_const t m.bStar).div (a.dR t) (a.R_pos t).ne').congr_deriv ?_
  est [a.R_pos t]

private lemma scale_eq (t : ℝ) :
    a.τ' t / a.R t ^ 4 = m.bStar / a.R t * m.rate (a.Z t) / m.star / 2 := by
  rw [τ'_eq]
  have hb := a.pos.bStar_pos
  have hr := a.R_pos t
  have hs := a.pos.star_pos
  field_simp
  est [a.pos.bStar_sq]

lemma dP (D : Wall) (hi : m.Interior (a.Z t)) :
    HasDerivAt a.P
      (a.φ' D t * a.J D t - a.τ' t / a.R t ^ 4 * m.V (a.Z t).theta) t := by
  refine ((a.dscale t).mul (a.hz.hasDerivAt_v_of_interior hi)).congr_deriv ?_
  rw [φ', J, a.scale_eq]
  linear_combination -(m.bStar / a.R t * m.rate (a.Z t) / 2) * (a.valid t).energy hi
    - (m.bStar / a.R t * m.rate (a.Z t) * m.w (a.Z t) ^ 2) * D.sgn_sq

lemma dJ (D : Wall) (hi : m.Interior (a.Z t)) :
    HasDerivAt (a.J D)
      (-(a.φ' D t * a.P t) + a.τ' t / a.R t ^ 4 * (D.sgn * m.V' (a.Z t).theta)) t := by
  refine ((a.dscale t).mul ((a.hz.hasDerivAt_w hi).const_mul D.sgn)).congr_deriv ?_
  rw [φ', P, a.scale_eq]
  ring

private lemma dX'_interior (D : Wall) (hi : m.Interior (a.Z t)) :
    HasDerivAt (a.X' D)
      (a.τ' t * (-m.H D (a.Y D t / a.X D t) / a.X D t ^ 2)) t := by
  rw [funext (a.X'_eq D)]
  have h := a.dφ D t
  refine (((a.dP D hi).mul h.cos).sub ((a.dJ D hi).mul h.sin)).congr_deriv ?_
  rw [a.ratio, X_eq, mul_pow, ← pow_mul, ← div_div]
  linear_combination -(a.τ' t / a.R t ^ 4) * (a.pos.H_force D hi)

lemma dY' (D : Wall) (hi : m.Interior (a.Z t)) :
    HasDerivAt (a.Y' D)
      (a.τ' t * (-m.K D (a.Y D t / a.X D t) / a.Y D t ^ 2)) t := by
  rw [funext (a.Y'_eq D)]
  have h := a.dφ D t
  refine (((a.dP D hi).mul h.sin).add ((a.dJ D hi).mul h.cos)).congr_deriv ?_
  rw [a.ratio, Y_eq, mul_pow, ← pow_mul, ← div_div]
  linear_combination -(a.τ' t / a.R t ^ 4) * (a.pos.K_force D hi)

lemma ratio_mem (hd : ¬ m.Contact D.other (a.Z t)) :
    a.Y D t / a.X D t ∈ Ico 0 (tan m.alpha) :=
  a.hz.Y_div_X_mem a.hρ hd

private lemma extend {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f t)
    (hg : ContinuousAt g t) (hd : ∀ᶠ s in 𝓝[≠] t, HasDerivAt f (g s) s) :
    HasDerivAt f (g t) t := by
  refine hf.differentiableAt.hasDerivAt.congr_deriv ?_
  have ht : Tendsto g (𝓝[≠] t) (𝓝 (deriv f t)) :=
    hf.deriv.continuousAt.continuousWithinAt.tendsto.congr' (hd.mono fun _ h => h.deriv)
  exact tendsto_nhds_unique ht hg.continuousWithinAt

lemma continuous_τ' : Continuous a.τ' := by
  have he : a.τ' = deriv a.τ := funext fun t => (a.dτ t).deriv.symm
  rw [he]
  have ha (t : ℝ) : AnalyticAt ℝ a.τ t := analyticAt_const.mul (a.hz.analyticAt_time_T t)
  exact continuous_iff_continuousAt.mpr fun t => (ha t).deriv.continuousAt

lemma dX' (hd : ¬ m.Contact D.other (a.Z t)) :
    HasDerivAt (a.X' D)
      (a.τ' t * (-m.H D (a.Y D t / a.X D t) / a.X D t ^ 2)) t := by
  refine extend (g := fun t => a.τ' t * (-m.H D (a.Y D t / a.X D t) / a.X D t ^ 2)) ?_ ?_
    ((a.hz.eventually_interior t).mono fun _ hi => a.dX'_interior D hi)
  · have hr : AnalyticAt ℝ a.R t := analyticAt_const.mul (a.hz.analyticAt_time_R t)
    exact ((a.valid t).analyticAt_x' (a.R_pos t) hd).comp_of_eq
      (f := fun s => (m, a.R s, a.Z s))
      (analyticAt_const.prod (hr.prod (a.hz.analyticAt_time_flow t))) rfl
  · have hx := (a.dX D t).continuousAt
    have hn := (a.X_pos D t).ne'
    have hr := (a.dY D t).continuousAt.div hx hn
    have hc := (fix_left (a.pos.analyticAt_H D (a.ratio_mem hd))).continuousAt
    have hh := hc.comp (f := a.Y D / a.X D) (x := t) hr
    exact a.continuous_τ'.continuousAt.mul (hh.neg.div (hx.pow 2) (pow_ne_zero _ hn))

end Track

lemma Valid.hasDerivAt_X (hz : m.Valid z) (hρ : 0 < ρ) (D : Wall) (t : ℝ) :
    HasDerivAt (m.X D ρ z) (m.clock' ρ z t * m.X' D ρ z t) t :=
  (⟨z, ρ, hz, hρ⟩ : m.Track).dX D t

lemma Valid.hasDerivAt_Y (hz : m.Valid z) (hρ : 0 < ρ) (D : Wall) (t : ℝ) :
    HasDerivAt (m.Y D ρ z) (m.clock' ρ z t * m.Y' D ρ z t) t :=
  (⟨z, ρ, hz, hρ⟩ : m.Track).dY D t

lemma Valid.hasDerivAt_X' (hz : m.Valid z) (hρ : 0 < ρ)
    (hd : ¬ m.Contact D.other (m.flow z t)) :
    HasDerivAt (m.X' D ρ z)
      (m.clock' ρ z t * (-m.H D (m.Y D ρ z t / m.X D ρ z t) / (m.X D ρ z t)^2)) t :=
  (⟨z, ρ, hz, hρ⟩ : m.Track).dX' hd

lemma Valid.hasDerivAt_Y' (hz : m.Valid z) (hρ : 0 < ρ) (D : Wall)
    (hi : m.Interior (m.flow z t)) :
    HasDerivAt (m.Y' D ρ z)
      (m.clock' ρ z t * (-m.K D (m.Y D ρ z t / m.X D ρ z t) / (m.Y D ρ z t)^2)) t :=
  (⟨z, ρ, hz, hρ⟩ : m.Track).dY' D hi

/-! ## Components and change of frame -/

namespace Track
variable (a : Track m)

lemma J_other (D : Wall) (t : ℝ) : a.J D.other t = -a.J D t := by
  unfold J
  rw [Wall.sgn_other, neg_mul, mul_neg]

lemma X_other (D : Wall) (t : ℝ) :
    a.X D.other t = cos m.alpha * a.X D t + sin m.alpha * a.Y D t := by
  simp only [X_eq, Y_eq, φ, ang_other, cos_sub]
  ring

lemma Y_other (D : Wall) (t : ℝ) :
    a.Y D.other t = sin m.alpha * a.X D t - cos m.alpha * a.Y D t := by
  simp only [X_eq, Y_eq, φ, ang_other, sin_sub]
  ring

lemma X'_other (D : Wall) (t : ℝ) :
    a.X' D.other t = cos m.alpha * a.X' D t + sin m.alpha * a.Y' D t := by
  simp only [X'_eq, Y'_eq, J_other, φ, ang_other, sin_sub, cos_sub]
  ring

lemma Y'_other (D : Wall) (t : ℝ) :
    a.Y' D.other t = sin m.alpha * a.X' D t - cos m.alpha * a.Y' D t := by
  simp only [X'_eq, Y'_eq, J_other, φ, ang_other, sin_sub, cos_sub]
  ring

lemma P_sin (D : Wall) (t : ℝ) :
    a.P t * sin m.alpha =
      a.X' D t * sin (a.φ D.other t) + a.X' D.other t * sin (a.φ D t) := by
  have he : m.alpha = a.φ D t + a.φ D.other t := by
    unfold φ
    rw [ang_other, add_sub_cancel]
  rw [he, sin_add, X'_eq, X'_eq, J_other]
  ring

lemma velocity_sq (D : Wall) (t : ℝ) :
    a.P t ^ 2 + a.J D t ^ 2 = a.X' D t ^ 2 + a.Y' D t ^ 2 := by
  rw [X'_eq, Y'_eq]
  linear_combination -(a.P t ^ 2 + a.J D t ^ 2) * sin_sq_add_cos_sq (a.φ D t)

lemma P_eq (D : Wall) (t : ℝ) :
    a.P t = a.X' D t * cos (a.φ D t) + a.Y' D t * sin (a.φ D t) := by
  rw [X'_eq, Y'_eq]
  linear_combination -a.P t * sin_sq_add_cos_sq (a.φ D t)

lemma J_eq (D : Wall) (t : ℝ) :
    a.J D t = a.Y' D t * cos (a.φ D t) - a.X' D t * sin (a.φ D t) := by
  rw [X'_eq, Y'_eq]
  linear_combination -a.J D t * sin_sq_add_cos_sq (a.φ D t)

end Track
end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge
