module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Core
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Minimum

/-!
# State identities for regularized collinear dynamics

Validity, analyticity and equations of the regularized field.
-/

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
open Set Filter
open scoped Topology

namespace State
variable (z : State)

lemma analyticAt_q : AnalyticAt ℝ q z := analyticAt_fst
lemma analyticAt_theta : AnalyticAt ℝ theta z := analyticAt_fst.comp analyticAt_snd
lemma analyticAt_v : AnalyticAt ℝ v z :=
  analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
lemma analyticAt_n : AnalyticAt ℝ n z :=
  analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)

lemma analyticAt_slow : AnalyticAt ℝ slow z :=
  ((analyticAt_const.add (z.analyticAt_q.pow 2)).add (z.analyticAt_v.pow 2)).inv
    (inv_pos.mp z.slow_pos).ne'

lemma analyticAt_rev : AnalyticAt ℝ rev z :=
  z.analyticAt_q.prod (z.analyticAt_theta.prod (z.analyticAt_v.neg.prod z.analyticAt_n.neg))

lemma continuous_q : Continuous q := continuous_fst
lemma continuous_theta : Continuous theta := continuous_snd.fst
lemma continuous_v : Continuous v := continuous_snd.snd.fst
lemma continuous_n : Continuous n := continuous_snd.snd.snd
lemma continuous_slow : Continuous slow :=
  continuous_iff_continuousAt.mpr fun z => z.analyticAt_slow.continuousAt
lemma continuous_rev : Continuous rev :=
  continuous_iff_continuousAt.mpr fun z => z.analyticAt_rev.continuousAt

end State

namespace Wedge
open Wall
variable {m : Wedge} {z : State} {D : Wall}

/-! ## Interior and contacts -/

lemma Interior.not_contact (hi : m.Interior z) (D : Wall) : ¬ m.Contact D z :=
  (m.ang_mem_Ioo D hi).1.ne'

lemma Contact.not_interior (hd : m.Contact D z) : ¬ m.Interior z :=
  fun hi => hi.not_contact D hd

lemma Contact.theta_eq (hd : m.Contact D z) : z.theta = m.ang D 0 := by
  rw [← hd, m.ang_ang]

lemma Contact.reg_eq (hd : m.Contact D z) : m.reg z.theta = 0 := by rw [hd.theta_eq, reg_wall]

lemma Contact.rate_eq (hd : m.Contact D z) : m.rate z = 0 := by rw [rate, hd.reg_eq, mul_zero]

lemma Contact.not_other (hd : m.Contact D z) (hm : m.Pos) : ¬ m.Contact D.other z := by
  rw [Contact, ang_other, hd, sub_zero]
  exact hm.alpha_pos.ne'

lemma isOpen_interior (m : Wedge) : IsOpen {z | m.Interior z} :=
  isOpen_Ioo.preimage State.continuous_theta

lemma isClosed_contact (m : Wedge) (D : Wall) : IsClosed {z | m.Contact D z} :=
  isClosed_eq ((continuous_iff_continuousAt.mpr fun θ =>
    (m.hasDerivAt_ang D θ).continuousAt).comp State.continuous_theta) continuous_const

lemma Valid.interior_or_contact (hz : m.Valid z) :
    m.Interior z ∨ ∃ D, m.Contact D z := by
  rcases hz.theta_mem.1.eq_or_lt with hl | hl
  · exact .inr ⟨A, hl.symm⟩
  rcases hz.theta_mem.2.eq_or_lt with hr | hr
  · exact .inr ⟨B, sub_eq_zero.mpr hr.symm⟩
  exact .inl ⟨hl, hr⟩

lemma Valid.interior (hz : m.Valid z)
    (hd : ¬ m.Contact D z) (he : ¬ m.Contact D.other z) : m.Interior z := by
  rcases hz.interior_or_contact with hi | ⟨d, h⟩
  · exact hi
  cases D <;> cases d
  · exact (hd h).elim
  · exact (he h).elim
  · exact (he h).elim
  · exact (hd h).elim

lemma Valid.n_eq_zero (hz : m.Valid z) (hd : m.Contact D z) : z.n = 0 := by
  apply sq_eq_zero_iff.mp
  rw [hz.sq, hd.reg_eq, zero_mul]

lemma Valid.rate_nonneg (hz : m.Valid z) : 0 ≤ m.rate z :=
  mul_nonneg z.slow_pos.le (hz.pos.reg_nonneg hz.theta_mem)

lemma Valid.rate_pos (hz : m.Valid z) (hi : m.Interior z) : 0 < m.rate z :=
  mul_pos z.slow_pos (hz.pos.reg_pos hi)

/-! ## Energy -/

lemma Interior.reg_mul_w (hi : m.Interior z) (hm : m.Pos) :
    m.reg z.theta * m.w z = z.n :=
  mul_div_cancel₀ _ (hm.reg_pos hi).ne'

private lemma Pos.u_interior (hm : m.Pos) (hi : m.Interior z) :
    m.u z = m.reg z.theta * ((m.V z.theta + z.q) / m.star - z.v^2) := by
  rw [u, hm.regV_eq hi, mul_div_assoc, ← mul_add, add_div, add_sub_assoc]

lemma Pos.valid_iff_energy (hm : m.Pos) (hi : m.Interior z) :
    m.Valid z ↔ z.v^2 + (m.w z)^2 = (m.V z.theta + z.q) / m.star := by
  have hs : m.Valid z ↔ z.n^2 = m.reg z.theta * m.u z :=
    ⟨Valid.sq, fun h => ⟨hm, Ioo_subset_Icc_self hi, h⟩⟩
  rw [hs, ← hi.reg_mul_w hm, hm.u_interior hi, mul_pow, ← mul_assoc, ← pow_two,
    mul_right_inj' (pow_ne_zero _ (hm.reg_pos hi).ne'), eq_sub_iff_add_eq, add_comm]

lemma Valid.energy (hz : m.Valid z) (hi : m.Interior z) :
    z.v^2 + (m.w z)^2 = (m.V z.theta + z.q) / m.star :=
  (hz.pos.valid_iff_energy hi).mp hz

lemma Valid.u_eq (hz : m.Valid z) (hi : m.Interior z) :
    m.u z = m.reg z.theta * (m.w z)^2 := by
  rw [hz.pos.u_interior hi, ← hz.energy hi, add_sub_cancel_left]

lemma Valid.u_pos (hz : m.Valid z) (hd : m.Contact D z) : 0 < m.u z := by
  rw [u, hd.reg_eq, zero_mul, add_zero]
  exact div_pos (hz.pos.regV_pos hz.theta_mem) hz.pos.star_pos

lemma Valid.u_nonneg (hz : m.Valid z) : 0 ≤ m.u z := by
  rcases hz.interior_or_contact with hi | ⟨d, hd⟩
  · rw [hz.u_eq hi]
    exact mul_nonneg (hz.pos.reg_pos hi).le (sq_nonneg _)
  · exact (hz.u_pos hd).le

/-! ## Launch states -/

lemma contact_launch (m : Wedge) (D : Wall) (q v : ℝ) :
    m.Contact D (m.launch D q v) :=
  m.ang_ang D _

lemma Valid.launch_eq (hz : m.Valid z) (hd : m.Contact D z) :
    m.launch D z.q z.v = z :=
  State.ext rfl hd.theta_eq.symm rfl (hz.n_eq_zero hd).symm

lemma Pos.valid_launch (hm : m.Pos) (D : Wall) (q v : ℝ) :
    m.Valid (m.launch D q v) := by
  refine ⟨hm, m.ang_mem_Icc D ⟨le_rfl, hm.alpha_pos.le⟩, ?_⟩
  rw [(m.contact_launch D q v).reg_eq, n_launch, sq, zero_mul, zero_mul]

lemma Pos.interior_euler (hm : m.Pos) (v : ℝ) : m.Interior (m.euler v) :=
  hm.theta_mem A

lemma w_euler (m : Wedge) (v : ℝ) : m.w (m.euler v) = 0 := by
  rw [w, n_euler, zero_div]

lemma Pos.valid_euler (hm : m.Pos) {v : ℝ} (hv : v^2 = 1) :
    m.Valid (m.euler v) := by
  rw [hm.valid_iff_energy (hm.interior_euler v), w_euler, q_euler, v_euler,
    theta_euler, hv, add_zero, ← star, div_self hm.star_pos.ne', sq, zero_mul, add_zero]

lemma Pos.valid_plus (hm : m.Pos) : m.Valid (m.euler 1) :=
  hm.valid_euler (one_pow _)
lemma Pos.valid_minus (hm : m.Pos) : m.Valid (m.euler (-1)) :=
  hm.valid_euler ((neg_sq _).trans (one_pow _))

/-! ## Analyticity -/

private lemma liftState {f : State → ℝ} (m : Wedge) (hf : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (fun p : Wedge × State => f p.2) (m, z) :=
  hf.comp_of_eq analyticAt_snd rfl

private lemma liftAngle {f : Wedge × ℝ → ℝ} (z : State)
    (hf : AnalyticAt ℝ f (m, z.theta)) :
    AnalyticAt ℝ (fun p : Wedge × State => f (p.1, p.2.theta)) (m, z) :=
  hf.comp_of_eq (analyticAt_fst.prod (liftState m z.analyticAt_theta)) rfl

lemma Pos.analyticAt_rate (hm : m.Pos) (z : State) :
    AnalyticAt ℝ (fun p : Wedge × State => p.1.rate p.2) (m, z) :=
  (liftState m z.analyticAt_slow).mul (liftAngle z (hm.analyticAt_reg _))

lemma Pos.analyticAt_u (hm : m.Pos) (hz : z.theta ∈ Icc 0 m.alpha) :
    AnalyticAt ℝ (fun p : Wedge × State => p.1.u p.2) (m, z) := by
  have hstar := lift_left z hm.analyticAt_star
  have h₁ := (liftAngle z (hm.analyticAt_regV hz)).div hstar hm.star_pos.ne'
  have h₂ := ((liftState m z.analyticAt_q).div hstar hm.star_pos.ne').sub
    ((liftState m z.analyticAt_v).pow 2)
  exact h₁.add ((liftAngle z (hm.analyticAt_reg _)).mul h₂)

lemma Pos.analyticAt_w (hm : m.Pos) (hi : m.Interior z) :
    AnalyticAt ℝ (fun p : Wedge × State => p.1.w p.2) (m, z) :=
  (liftState m z.analyticAt_n).div (liftAngle z (hm.analyticAt_reg _)) (hm.reg_pos hi).ne'

private lemma Pos.analyticAt_ru (hm : m.Pos) (hz : z.theta ∈ Icc 0 m.alpha) :
    AnalyticAt ℝ (fun p : Wedge × State => p.1.reg p.2.theta * p.1.u p.2) (m, z) :=
  (liftAngle z (hm.analyticAt_reg _)).mul (hm.analyticAt_u hz)

private lemma Pos.analyticAt_spin (hm : m.Pos) (hz : z.theta ∈ Icc 0 m.alpha) :
    AnalyticAt ℝ (fun p : Wedge × State => p.1.spin p.2) (m, z) := by
  have h : AnalyticAt ℝ (fun p : (Wedge × State) × ℝ =>
      (p.1.1, p.1.2.q, p.2, p.1.2.v, p.1.2.n)) ((m, z), z.theta) :=
    (lift_left _ analyticAt_fst).prod ((lift_left _ (liftState m z.analyticAt_q)).prod
      (analyticAt_snd.prod (lift_left _
        ((liftState m z.analyticAt_v).prod (liftState m z.analyticAt_n)))))
  have k := partial_analytic ((hm.analyticAt_ru hz).comp_of_eq h rfl)
  have hs := k.comp_of_eq (analyticAt_id.prod (liftState m z.analyticAt_theta)) rfl
  exact hs

lemma Pos.analyticAt_field (hm : m.Pos) (hz : z.theta ∈ Icc 0 m.alpha) :
    AnalyticAt ℝ (fun p : Wedge × State => p.1.field p.2) (m, z) := by
  have hd := hm.analyticAt_rate z
  have hv := hd.mul (liftState m z.analyticAt_v)
  have hs := liftState m z.analyticAt_slow
  have hq := liftState m z.analyticAt_q
  have hn := liftState m z.analyticAt_n
  have v := ((hs.mul (hm.analyticAt_u hz)).add
    ((hd.mul hq).div (lift_left z hm.analyticAt_star) hm.star_pos.ne')).div
    (analyticAt_const (v := (2 : ℝ))) two_ne_zero
  have n := ((hs.mul (hm.analyticAt_spin hz)).sub (hv.mul hn)).div
    (analyticAt_const (v := (2 : ℝ))) two_ne_zero
  exact (hv.mul hq).prod ((hs.mul hn).prod (v.prod n))

lemma Pos.analyticAt_launch (hm : m.Pos) (D : Wall) (q v : ℝ) :
    AnalyticAt ℝ (fun p : Wedge × ℝ × ℝ => p.1.launch D p.2.1 p.2.2) (m, q, v) := by
  have h : AnalyticAt ℝ (fun k : Wedge => k.ang D 0) m :=
    (hm.analyticAt_ang D 0).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  exact (analyticAt_fst.comp analyticAt_snd).prod ((lift_left (q, v) h).prod
    ((analyticAt_snd.comp analyticAt_snd).prod analyticAt_const))

lemma isClosed_valid (m : Wedge) : IsClosed {z | m.Valid z} := by
  apply isClosed_iff_frequently.mpr
  intro z h
  change ∃ᶠ y in 𝓝 z, m.Valid y at h
  obtain ⟨_, hy⟩ := h.exists
  have ht : z.theta ∈ Icc 0 m.alpha := isClosed_Icc.mem_of_frequently_of_tendsto
    (h.mono fun _ hv => hv.theta_mem) (State.continuous_theta.tendsto z)
  exact ⟨hy.pos, ht, tendsto_nhds_unique_of_frequently_eq
    ((State.continuous_n.tendsto z).pow 2)
    (fix_left (hy.pos.analyticAt_ru ht)).continuousAt
    (h.mono fun _ hv => hv.sq)⟩

/-! ## Field identities -/

lemma field_rev (m : Wedge) (z : State) :
    m.field z.rev = -(m.field z).rev := by
  have hs : m.spin z.rev = m.spin z := by
    simp only [spin, u, State.theta_mk, State.q_mk, State.v_mk,
      State.theta_rev, State.q_rev, State.v_rev, neg_sq]
  simp only [field, hs, rate_rev, State.v_rev, State.q_rev, State.slow_rev,
    State.n_rev, u_rev, mul_neg, neg_mul, neg_neg]
  exact State.ext rfl rfl (neg_neg _).symm (neg_neg _).symm

lemma field_q (m : Wedge) (z : State) :
    (m.field z).q = m.rate z * z.v * z.q := rfl

lemma field_theta (m : Wedge) (z : State) :
    (m.field z).theta = z.slow * z.n := rfl

lemma field_v (m : Wedge) (z : State) :
    (m.field z).v = (z.slow * m.u z + m.rate z * z.q / m.star) / 2 := rfl

private lemma Pos.deriv_reg (hm : m.Pos) (θ : ℝ) :
    HasDerivAt m.reg (deriv m.reg θ) θ :=
  (fix_left (hm.analyticAt_reg θ)).differentiableAt.hasDerivAt

private lemma u_slice (hu : DifferentiableAt ℝ m.u z) :
    DifferentiableAt ℝ (fun θ => m.u (z.q, θ, z.v, z.n)) z.theta :=
  DifferentiableAt.comp (f := fun θ => (z.q, θ, z.v, z.n)) z.theta hu
    ((differentiableAt_const _).prodMk
      (differentiableAt_id.prodMk (differentiableAt_const (z.v, z.n))))

private lemma Pos.hasDeriv_spin (hm : m.Pos) (hu : DifferentiableAt ℝ m.u z) :
    HasDerivAt (fun θ => m.reg θ * m.u (z.q, θ, z.v, z.n)) (m.spin z) z.theta :=
  ((hm.deriv_reg _).differentiableAt.mul (u_slice hu)).hasDerivAt

private lemma Valid.spin_wall (hz : m.Valid z) (hd : m.Contact D z) :
    m.spin z = D.sgn * Real.sin m.alpha * m.u z := by
  have hu := (fix_left (hz.pos.analyticAt_u hz.theta_mem)).differentiableAt
  rw [(hz.pos.hasDeriv_spin hu).unique ((hz.pos.deriv_reg _).fun_mul (u_slice hu).hasDerivAt),
      hd.reg_eq, zero_mul, add_zero]
  rw [show deriv m.reg z.theta = _ from
    (congrArg (deriv m.reg) hd.theta_eq).trans (m.deriv_reg_wall D)]
  rfl

lemma Valid.sgn_field_n (hz : m.Valid z) (hd : m.Contact D z) :
    0 < D.sgn * (m.field z).n := by
  rw [field, State.n_mk, hd.rate_eq, zero_mul, zero_mul, sub_zero, hz.spin_wall hd,
    ← mul_div_assoc, mul_left_comm D.sgn z.slow, ← mul_assoc D.sgn, ← mul_assoc D.sgn,
    ← pow_two, D.sgn_sq, one_mul]
  exact div_pos (mul_pos z.slow_pos
    (mul_pos hz.pos.sin_alpha_pos (hz.u_pos hd))) zero_lt_two

lemma Valid.field_theta (hz : m.Valid z) (hi : m.Interior z) :
    (m.field z).theta = m.rate z * m.w z := by
  rw [Wedge.field_theta, rate, mul_assoc, hi.reg_mul_w hz.pos]

lemma Valid.field_v (hz : m.Valid z) (hi : m.Interior z) :
    (m.field z).v = m.rate z * ((m.w z)^2 + z.q / m.star) / 2 := by
  rw [Wedge.field_v, hz.u_eq hi, ← mul_assoc, ← rate, mul_div_assoc, ← mul_add]

private lemma Valid.spin_interior (hz : m.Valid z) (hi : m.Interior z) :
    m.spin z = deriv m.reg z.theta * (m.reg z.theta * (m.w z)^2) +
      m.reg z.theta * (deriv m.reg z.theta * (m.w z)^2 +
        m.reg z.theta * (m.V' z.theta / m.star)) := by
  have hV := ((((hz.pos.hasDerivAt_V hi).add_const z.q).div_const m.star).sub_const (z.v ^ 2))
  have h := hz.pos.deriv_reg z.theta
  have hu : HasDerivAt (fun θ => m.u (z.q, θ, z.v, z.n))
      (deriv m.reg z.theta * (m.w z)^2 + m.reg z.theta * (m.V' z.theta / m.star)) z.theta := by
    rw [show (m.w z)^2 = (m.V z.theta + z.q) / m.star - z.v^2 from by
      rw [← hz.energy hi, add_sub_cancel_left]]
    exact (h.fun_mul hV).congr_of_eventuallyEq
      ((isOpen_Ioo.eventually_mem hi).mono fun θ hθ =>
        hz.pos.u_interior (z := (z.q, θ, z.v, z.n)) hθ)
  rw [← hz.u_eq hi]
  exact (h.fun_mul hu).deriv

lemma Valid.field_n (hz : m.Valid z) (hi : m.Interior z) :
    (m.field z).n = m.rate z *
      (deriv m.reg z.theta * (m.w z)^2 +
        m.reg z.theta * (m.V' z.theta / m.star - z.v * m.w z) / 2) := by
  rw [field, State.n_mk, hz.spin_interior hi, rate, ← hi.reg_mul_w hz.pos]
  ring

lemma Pos.field_euler (hm : m.Pos) {v : ℝ} (hv : v^2 = 1) :
    m.field (m.euler v) = 0 := by
  have hz := hm.valid_euler hv
  have hi := hm.interior_euler v
  change m.field (m.euler v) = (0, 0, 0, 0)
  apply State.ext
  · rw [field_q, q_euler, mul_zero, State.q_mk]
  · rw [field_theta, n_euler, mul_zero, State.theta_mk]
  · rw [hz.field_v hi, q_euler, w_euler, zero_div, sq, zero_mul, add_zero,
      mul_zero, zero_div, State.v_mk]
  · rw [hz.field_n hi, w_euler, theta_euler, hm.V'_theta]
    simp only [sq, mul_zero, zero_div, sub_zero, add_zero, State.n_mk]

/-! ## Energy defect

The field was chosen tangent to the regularized constraint, with
a multiplicative evolution law for its defect.
-/

namespace Ambient

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℝ → E × F} {p : E × F} {t : ℝ}

lemma deriv_fst (h : HasDerivAt f p t) : HasDerivAt (fun s => (f s).1) p.1 t := by
  have hd := (hasFDerivAt_fst (p := f t) (𝕜 := ℝ)).comp_hasDerivAt t h
  exact hd

lemma deriv_snd (h : HasDerivAt f p t) : HasDerivAt (fun s => (f s).2) p.2 t := by
  have hd := (hasFDerivAt_snd (p := f t) (𝕜 := ℝ)).comp_hasDerivAt t h
  exact hd

end

@[expose] noncomputable def defect (m : Wedge) (z : State) : ℝ :=
  z.n^2 - m.reg z.theta * m.u z

private noncomputable def a (m : Wedge) (z : State) : ℝ := z.q / m.star - z.v^2

variable {f : ℝ → State} {t : ℝ}

private lemma deriv_sq {g : ℝ → ℝ} {p : ℝ} (h : HasDerivAt g p t) :
    HasDerivAt (fun s => (g s)^2) (2 * g t * p) t := by
  simp only [sq]
  exact (h.fun_mul h).congr_deriv (by rw [mul_comm p, mul_assoc, two_mul])

private lemma deriv_a (hf : HasDerivAt f (m.field (f t)) t) :
    HasDerivAt (fun s => a m (f s)) (-(f t).slow * (f t).v * m.u (f t)) t := by
  have hq : HasDerivAt (fun s => (f s).q) (m.field (f t)).q t := deriv_fst hf
  have hv : HasDerivAt (fun s => (f s).v) (m.field (f t)).v t :=
    deriv_fst (deriv_snd (deriv_snd hf))
  rw [field_q] at hq
  rw [field_v] at hv
  have h := (hq.div_const m.star).fun_sub (deriv_sq hv)
  exact h.congr_deriv (by ring)

private lemma split (m : Wedge) (z y : State) :
    m.reg y.theta * m.u y = m.reg y.theta * m.u (z.q, y.theta, z.v, z.n)
      + m.reg y.theta ^ 2 * (a m y - a m z) := by
  rw [sq, mul_assoc, ← mul_add]
  change _ = m.reg y.theta *
    ((m.regV y.theta / m.star + m.reg y.theta * a m z) + _)
  rw [add_assoc, ← mul_add, add_sub_cancel]
  rfl

lemma deriv_defect (hm : m.Pos) (hf : HasDerivAt f (m.field (f t)) t)
    (hu : DifferentiableAt ℝ m.u (f t)) :
    HasDerivAt (fun s => defect m (f s))
      (-(m.rate (f t) * (f t).v * defect m (f t))) t := by
  have ht : HasDerivAt (fun s => (f s).theta) (m.field (f t)).theta t :=
    deriv_fst (deriv_snd hf)
  have hn : HasDerivAt (fun s => (f s).n) (m.field (f t)).n t :=
    deriv_snd (deriv_snd (deriv_snd hf))
  have h₁ := (hm.hasDeriv_spin hu).comp t ht
  have h₂ := (deriv_sq ((hm.deriv_reg _).comp t ht)).fun_mul
    ((deriv_a hf).sub_const (a m (f t)))
  have h := (deriv_sq hn).fun_sub (h₁.fun_add h₂)
  have k := h.congr_of_eventuallyEq (Eventually.of_forall fun s =>
    congrArg ((f s).n ^ 2 - ·) (split m (f t) (f s)))
  refine k.congr_deriv ?_
  rw [sub_self, mul_zero, zero_add, Function.comp_apply, field_theta, defect]
  simp only [field, State.n_mk, rate]
  ring

end Ambient

/-! ## Bounds and compactness -/

lemma reg_le_one (m : Wedge) (θ : ℝ) : m.reg θ ≤ 1 := by
  unfold reg
  refine le_trans (le_abs_self _) ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (Real.abs_sin_le_one _)

lemma Pos.exists_bound_u (hm : m.Pos) (Q : ℝ) :
    ∃ B, ∀ z, m.Valid z → z.q ≤ Q → m.u z ≤ B := by
  have hc : ContinuousOn (fun θ => m.u (Q, θ, 0, 0)) (Icc 0 m.alpha) := by
    intro θ hθ
    exact ((fix_left (hm.analyticAt_u (z := (Q, θ, 0, 0)) hθ)).continuousAt.comp
      (f := fun θ => (Q, θ, 0, 0)) (continuousAt_const.prodMk
        (continuousAt_id.prodMk continuousAt_const))).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨B, fun z hz hq => le_trans ?_ (hB (mem_image_of_mem _ hz.theta_mem))⟩
  simp only [u, State.theta_mk, State.q_mk, State.v_mk, zero_pow (by decide : 2 ≠ 0), sub_zero]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((sub_le_self _ (sq_nonneg _)).trans (div_le_div_of_nonneg_right hq hm.star_pos.le))
    (hm.reg_nonneg hz.theta_mem))

lemma Pos.exists_bound_n (hm : m.Pos) (Q : ℝ) :
    ∃ B, ∀ z, m.Valid z → z.q ≤ Q → |z.n| ≤ B := by
  obtain ⟨C, h⟩ := hm.exists_bound_u Q
  refine ⟨√C, fun z hz hq => Real.abs_le_sqrt ?_⟩
  rw [hz.sq]
  exact le_trans (mul_le_of_le_one_left hz.u_nonneg (m.reg_le_one _)) (h z hz hq)

lemma Pos.compact_valid (hm : m.Pos) (Q B : ℝ) :
    IsCompact {z | m.Valid z ∧ |z.q| ≤ Q ∧ |z.v| ≤ B} := by
  obtain ⟨C, h⟩ := hm.exists_bound_n Q
  have K : IsCompact
      (Icc (-Q) Q ×ˢ Icc 0 m.alpha ×ˢ Icc (-B) B ×ˢ Icc (-C) C) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  refine K.of_isClosed_subset ((m.isClosed_valid).inter
    ((isClosed_le State.continuous_q.abs continuous_const).inter
      (isClosed_le State.continuous_v.abs continuous_const))) ?_
  rintro z ⟨hz, hq, hv⟩
  exact ⟨abs_le.mp hq, hz.theta_mem, abs_le.mp hv, abs_le.mp (h z hz (abs_le.mp hq).2)⟩

/-! ## Local form at a contact

Near a valid state, the vanishing of the defect implies validity
(no extra angle condition). Near a D contact, the D contact locus
in valid states is simply `n = 0`.
-/

private lemma Valid.eventually_wall (hz : m.Valid z) (hd : m.Contact D z) :
    ∀ᶠ p : Wedge × State in 𝓝 (m, z),
      0 < p.1.u p.2 ∧
      -Real.pi < p.1.ang D p.2.theta ∧
      0 < p.1.ang D.other p.2.theta ∧
      0 < Real.sin (p.1.ang D.other p.2.theta) := by
  have hu := (hz.pos.analyticAt_u hz.theta_mem).continuousAt
  have h := (liftAngle z (hz.pos.analyticAt_ang D _)).continuousAt
  have h' := (liftAngle z (hz.pos.analyticAt_ang D.other _)).continuousAt
  have eq : m.ang D.other z.theta = m.alpha := by rw [ang_other, hd, sub_zero]
  exact (hu.eventually (lt_mem_nhds (hz.u_pos hd))).and <|
    (h.eventually (lt_mem_nhds ((neg_neg_of_pos Real.pi_pos).trans_eq hd.symm))).and <|
      (h'.eventually (lt_mem_nhds (hz.pos.alpha_pos.trans_eq eq.symm))).and <|
        (liftAngle z (hz.pos.analyticAt_sin_ang D.other _)).continuousAt.eventually
          (lt_mem_nhds (hz.pos.sin_alpha_pos.trans_eq (congrArg Real.sin eq.symm)))

lemma Valid.eventually_contact (hz : m.Valid z) (hd : m.Contact D z) :
    ∀ᶠ p : Wedge × State in 𝓝 (m, z), p.1.Valid p.2 →
      (p.1.Contact D p.2 ↔ p.2.n = 0) := by
  refine (hz.eventually_wall hd).mono ?_
  intro p hp hv
  refine ⟨hv.n_eq_zero, fun hn => ?_⟩
  by_contra h
  have hi := hv.interior h hp.2.2.1.ne'
  exact (mul_pos (hv.pos.reg_pos hi) hp.1).ne'
    (by rw [← hv.sq, hn, pow_two, zero_mul])

lemma Valid.interior_of_ne (hz : m.Valid z) (hn : z.n ≠ 0) : m.Interior z := by
  rcases hz.interior_or_contact with hi | ⟨_, hd⟩
  · exact hi
  · exact (hn (hz.n_eq_zero hd)).elim

lemma Valid.eventually_defect (hz : m.Valid z) :
    ∀ᶠ y in 𝓝 z, Ambient.defect m y = 0 → m.Valid y := by
  rcases hz.interior_or_contact with hi | ⟨D, hd⟩
  · exact ((m.isOpen_interior.eventually_mem hi).mono fun _ h eq =>
      ⟨hz.pos, Ioo_subset_Icc_self h, sub_eq_zero.mp eq⟩)
  have h := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hz.eventually_wall hd)
  refine h.mono fun y hy eq => ⟨hz.pos, ?_, sub_eq_zero.mp eq⟩
  have hr : 0 ≤ m.reg y.theta := nonneg_of_mul_nonneg_left
    ((sq_nonneg _).trans_eq (sub_eq_zero.mp eq)) hy.1
  rw [reg_eq _ D] at hr
  have hlo : 0 ≤ m.ang D y.theta := le_of_not_gt fun hn =>
    (nonneg_of_mul_nonneg_left hr hy.2.2.2).not_gt
      (Real.sin_neg_of_neg_of_neg_pi_lt hn hy.2.1)
  have hhi : 0 ≤ m.ang D.other y.theta := hy.2.2.1.le
  rw [ang_other] at hhi
  rw [← m.ang_ang D y.theta]
  exact m.ang_mem_Icc D ⟨hlo, sub_nonneg.mp hhi⟩

end Wedge
end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
