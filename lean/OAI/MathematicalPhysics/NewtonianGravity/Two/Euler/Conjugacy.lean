module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.EjectionSpec
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Ejection.Saddle
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Flow
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Local
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Ratio
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.ODE.ExistUnique

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Ejection
open Set Filter
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable (s : ArmSide) {m : Wedge}

/-! ### Eigenbasis -/

lemma p_gt (hm : m.Pos) : 3 < m.p := by
  rw [Wedge.p]
  est [hm.one_lt_nu]

lemma analytic_p (hm : m.Pos) : AnalyticAt ℝ Wedge.p m := by
  refine (analyticAt_const.fun_add ?_).fun_div analyticAt_const two_ne_zero
  exact AnalyticAt.ngSqrt (analyticAt_const.fun_add (analyticAt_const.fun_mul hm.analyticAt_nu))
    (by est [hm.one_lt_nu])

abbrev a (m : Wedge) := s.growth m

def b (m : Wedge) := a s m + s.sign

lemma a_gt (hm : m.Pos) : 1 < a s m := by
  cases s <;> simp only [a, ArmSide.growth] <;> est [p_gt hm]

lemma a_pos (hm : m.Pos) : 0 < a s m := zero_lt_one.trans (a_gt s hm)

lemma sign_sq : s.sign ^ 2 = 1 := by cases s <;> simp

lemma b_pos (hm : m.Pos) : 0 < b s m := by
  rw [b]; est [a_gt s hm, sign_sq s]

lemma add_pos_ab (hm : m.Pos) : 0 < a s m + b s m :=
  add_pos (a_pos s hm) (b_pos s hm)

lemma mul_ab (hm : m.Pos) : a s m * b s m = 2 * (1 + 2 * m.nu) := by
  cases s <;>
    simp only [a, b, ArmSide.growth, ArmSide.sign, Wedge.p] <;> est [hm.one_lt_nu]

lemma analytic_a (hm : m.Pos) : AnalyticAt ℝ (a s) m := by
  cases s
  · exact (analytic_p hm).fun_sub analyticAt_const
  · exact analytic_p hm

lemma analytic_b (hm : m.Pos) : AnalyticAt ℝ (b s) m :=
  (analytic_a s hm).fun_add analyticAt_const

section
open ContinuousLinearMap

/-- Eigenvectors `(1,a/2)` and `(1,-b/2)` in angular coordinates. -/
def basis (m : Wedge) : Plane →L[ℝ] Plane :=
  (fst ℝ ℝ ℝ + snd ℝ ℝ ℝ).prod
    ((a s m / 2) • fst ℝ ℝ ℝ - (b s m / 2) • snd ℝ ℝ ℝ)

lemma basis_apply (m : Wedge) (x) : basis s m x =
    (x.1 + x.2, a s m / 2 * x.1 - b s m / 2 * x.2) := rfl

def project (m : Wedge) : Plane →L[ℝ] Plane :=
  (a s m + b s m)⁻¹ •
    ((b s m) • fst ℝ ℝ ℝ + (2 : ℝ) • snd ℝ ℝ ℝ).prod
      ((a s m) • fst ℝ ℝ ℝ - (2 : ℝ) • snd ℝ ℝ ℝ)

lemma project_apply (m : Wedge) (y) : project s m y =
    ((a s m + b s m)⁻¹ * (b s m * y.1 + 2 * y.2),
     (a s m + b s m)⁻¹ * (a s m * y.1 - 2 * y.2)) := rfl

end

lemma project_basis (hm : m.Pos) (x) : project s m (basis s m x) = x := by
  rw [basis_apply, project_apply]
  apply Prod.ext <;> dsimp only <;> est [add_pos_ab s hm]

lemma basis_project (hm : m.Pos) (y) : basis s m (project s m y) = y := by
  rw [project_apply, basis_apply]
  apply Prod.ext <;> dsimp only <;> est [add_pos_ab s hm]

lemma basis_diag (hm : m.Pos) (x) :
    let y := basis s m x
    (2 * y.2, -s.sign * y.2 + (1 + 2 * m.nu) * y.1) =
      basis s m (a s m * x.1, -b s m * x.2) := by
  apply Prod.ext <;> simp only [basis_apply]
  · est
  · est [mul_ab s hm, show b s m = a s m + s.sign from rfl]

lemma analytic_basis (hm : m.Pos) (x) :
    AnalyticAt ℝ (fun p : Wedge × Plane => basis s p.1 p.2) (m, x) := by
  simp only [basis_apply]
  cd [analytic_a s hm, analytic_b s hm]

lemma analytic_project (hm : m.Pos) (x) :
    AnalyticAt ℝ (fun p : Wedge × Plane => project s p.1 p.2) (m, x) := by
  simp only [project_apply]
  cd [analytic_a s hm, analytic_b s hm]
  exact (add_pos_ab s hm).ne'

/-! ### Angular field

Write y = (θ*−θ, −w). In a neighborhood, radial v is determined
by scaled energy q and y. Here and below q means a dummy parameter
on the far side; the actual scaled energy there is zero (`s.tag q`). `G`
is the RHS for y (in our signed log variable); we diagonalize its
linearization to apply the saddle theorem.
-/

abbrev Data := Wedge × ℝ × Plane

def angle (x : Data) := x.1.theta .A - x.2.2.1
def energy (x : Data) := s.tag x.2.1
def radicand (x : Data) :=
  (x.1.V (angle x) + energy s x) / x.1.star - x.2.2.2 ^ 2
def root (x : Data) := √(radicand s x)

def G (x : Data) : Plane :=
  (2 * x.2.2.2 / root s x,
    -s.sign * x.2.2.2 - x.1.V' (angle x) / x.1.star / root s x)

lemma angle_zero (m : Wedge) (q) : angle (m, q, 0) = m.theta .A := sub_zero _

lemma angle_base (m : Wedge) : angle (m, 0) = m.theta .A := sub_zero _

lemma energy_zero (m : Wedge) : energy s (m, 0) = 0 := by cases s <;> rfl

lemma radicand_zero (hm : m.Pos) : radicand s (m, 0) = 1 := by
  rw [radicand, energy_zero, add_zero, angle_base]
  change m.star / m.star - (0 : ℝ) ^ 2 = 1
  rw [div_self hm.star_pos.ne', zero_pow (by decide), sub_zero]

lemma root_zero (hm : m.Pos) : root s (m, 0) = 1 := by
  rw [root, radicand_zero s hm, Real.sqrt_one]

lemma G_zero (hm : m.Pos) (q) : G s (m, q, 0) = 0 := by
  simp [G, angle_zero, hm.V'_theta]

lemma analytic_angle (hm : m.Pos) : AnalyticAt ℝ angle (m, 0) :=
  (Wedge.lift_left _ (hm.analyticAt_theta _)).fun_sub
    (AnalyticAt.ngFst (AnalyticAt.ngSnd (AnalyticAt.ngSnd analyticAt_id)))

lemma analytic_energy (m : Wedge) : AnalyticAt ℝ (energy s) (m, 0) := by
  cases s
  · exact AnalyticAt.ngFst (AnalyticAt.ngSnd analyticAt_id)
  · exact analyticAt_const

lemma analytic_radicand (hm : m.Pos) : AnalyticAt ℝ (radicand s) (m, 0) := by
  unfold radicand
  cd [hm.analyticAt_V (hm.theta_mem .A), analytic_angle hm, analytic_energy s m,
    hm.analyticAt_star]
  · rw [angle_base]
  · exact hm.star_pos.ne'

lemma analytic_root (hm : m.Pos) : AnalyticAt ℝ (root s) (m, 0) :=
  AnalyticAt.ngSqrt (analytic_radicand s hm) ((radicand_zero s hm).trans_ne one_ne_zero)

lemma analytic_G (hm : m.Pos) : AnalyticAt ℝ (G s) (m, 0) := by
  unfold G
  cd [hm.analyticAt_V' (hm.theta_mem .A), analytic_angle hm, hm.analyticAt_star,
    analytic_root s hm]
  · exact (root_zero s hm).trans_ne one_ne_zero
  · rw [angle_base]
  · exact hm.star_pos.ne'

lemma lin_G (hm : m.Pos) (v : ℝ × Plane) :
    Dx 0 v (fun z => G s (m, z)) (2 * v.2.2, -s.sign * v.2.2 + (1 + 2 * m.nu) * v.2.1) := by
  have h := (Dx.id 0 v).snd
  have ha : Dx 0 v (fun z => angle (m, z)) (-v.2.1) := h.fst.const_sub (m.theta .A)
  have hV := ha.postcomp (g := m.V') (g' := m.V'' (m.theta .A)) (by
    rw [angle_base]
    exact hm.hasDerivAt_V' (hm.theta_mem .A))
  have hR := Dx.fderiv (Wedge.fix_left (analytic_root s hm)).differentiableAt v
  have h0 := (root_zero s hm).trans_ne one_ne_zero
  apply Dx.prodMk
  · refine ((h.snd.const_mul _).div hR h0).congr ?_
    rw [root_zero s hm]
    simp
  · refine ((h.snd.const_mul _).sub ((hV.div_const m.star).div hR h0)).congr ?_
    rw [angle_base, hm.V'_theta, hm.V''_theta, root_zero s hm]
    est [hm.star_pos]

/-! ### Modal field is a saddle -/

def F (x : Data) := project s x.1 (G s (x.1, x.2.1, basis s x.1 x.2.2))

lemma analytic_F (hm : m.Pos) : AnalyticAt ℝ (F s) (m, 0) := by
  unfold F
  cd [analytic_basis s hm, analytic_G s hm, analytic_project s hm]
  exact Prod.ext rfl (Prod.ext rfl (map_zero _))

lemma lin_F (hm : m.Pos) (v : ℝ × Plane) :
    Dx 0 v (fun z => F s (m, z)) (a s m * v.2.1, -b s m * v.2.2) := by
  have hG := lin_G s hm (v.1, basis s m v.2)
  rw [basis_diag s hm] at hG
  have he : ((0 : ℝ × Plane).1, basis s m (0 : ℝ × Plane).2) = 0 := Prod.ext rfl (map_zero _)
  rw [← he] at hG
  have h := Dx.id 0 v
  have h' := hG.comp (f := fun y : ℝ × Plane => (y.1, basis s m y.2)) (x := 0)
    (h.fst.prodMk (h.snd.clm_comp (basis s m)))
  exact (h'.clm_comp (project s m)).congr (project_basis s hm _)

def saddle : Saddle Wedge where
  dom := {m | m.Pos}
  isOpen := by exact Wedge.isOpen_pos
  a := a s
  b := b s
  ha := a_gt s
  hb := b_pos s
  a_analytic := analytic_a s
  b_analytic := analytic_b s
  F := F s
  analytic := analytic_F s
  zero {m} hm q := by
    change project s m (G s (m, q, basis s m 0)) = 0
    rw [map_zero, G_zero s hm, map_zero]
  lin := lin_F s

/-! ### Recovering a state -/

def state (x : Data) : State :=
  (energy s x, angle x, s.sign * root s x, x.1.reg (angle x) * (-x.2.2.2))

def y (m : Wedge) (z : State) : Plane := (m.theta .A - z.theta, -m.w z)

def modes (m : Wedge) (z : State) := project s m (y m z)

/-- Region of our state coordinates. -/
structure Region (m : Wedge) (z : State) : Prop where
  valid : m.Valid z
  interior : m.Interior z
  sign : 0 < s.sign * z.v

lemma state_zero (hm : m.Pos) : state s (m, 0) = m.euler s.sign := by
  rw [state, energy_zero, angle_base, root_zero s hm, mul_one]
  simp [Wedge.euler]

lemma analytic_state (hm : m.Pos) : AnalyticAt ℝ (state s) (m, 0) := by
  unfold state
  cd [analytic_energy s m, analytic_angle hm, analytic_root s hm, hm.analyticAt_reg]

lemma w_state {x : Data} (hm : x.1.Pos) (hi : x.1.Interior (state s x)) :
    x.1.w (state s x) = -x.2.2.2 :=
  mul_div_cancel_left₀ _ (hm.reg_pos hi).ne'

lemma y_state {x : Data} (hr : Region s x.1 (state s x)) :
    y x.1 (state s x) = x.2.2 :=
  Prod.ext (sub_sub_cancel _ _)
    (show -x.1.w (state s x) = _ by rw [w_state s hr.valid.pos hr.interior, neg_neg])

lemma eventually_state (hm : m.Pos) :
    ∀ᶠ x in 𝓝 (m, 0), Region s x.1 (state s x) := by
  have ha := (analytic_angle hm).continuousAt
  have hi : angle (m, 0) ∈ Ioo 0 m.alpha := by rw [angle_base]; exact hm.theta_mem _
  have ha' := (Wedge.lift_left (0 : ℝ × Plane) hm.analyticAt_alpha).continuousAt
  have hr := (analytic_radicand s hm).continuousAt.eventually
    (lt_mem_nhds (zero_lt_one.trans_eq (radicand_zero s hm).symm))
  filter_upwards [continuousAt_fst.eventually hm.eventually, hr,
    ha.eventually (lt_mem_nhds hi.1),
    ha.eventually_lt ha' hi.2] with x hm hr h1 h2
  have hi : x.1.Interior (state s x) := ⟨h1, h2⟩
  change 0 < radicand s x at hr
  refine ⟨(hm.valid_iff_energy hi).mpr ?_, hi, ?_⟩
  · rw [w_state s hm hi]
    change (s.sign * √(radicand s x)) ^ 2 + _ = (x.1.V (angle x) + energy s x) / _
    rw [mul_pow, sign_sq, one_mul, Real.sq_sqrt hr.le, neg_sq, radicand, sub_add_cancel]
  · change 0 < s.sign * (s.sign * √(radicand s x))
    rw [← mul_assoc, ← sq, sign_sq, one_mul]
    exact Real.sqrt_pos.mpr hr

lemma region_euler (hm : m.Pos) : Region s m (m.euler s.sign) := by
  rw [← state_zero s hm]
  exact (eventually_state s hm).self_of_nhds

lemma modes_euler (m : Wedge) : modes s m (m.euler s.sign) = 0 := by
  have : y m (m.euler s.sign) = 0 := by simp [y, Wedge.w]
  rw [modes, this, map_zero]

variable {s} {z : State} {q : ℝ}

lemma angle_y (m : Wedge) (z : State) (q) : angle (m, q, y m z) = z.theta :=
  sub_sub_cancel _ _

lemma Region.root (h : Region s m z) (hq : z.q = s.tag q) :
    root s (m, q, y m z) = s.sign * z.v := by
  unfold Ejection.root
  rw [radicand, angle_y]
  change √((m.V z.theta + s.tag q) / m.star - (-m.w z) ^ 2) = _
  rw [← hq, ← h.valid.energy h.interior, neg_sq, add_sub_cancel_right]
  est [sign_sq s, h.sign]

lemma Region.recover (h : Region s m z) (hq : z.q = s.tag q) :
    state s (m, q, basis s m (modes s m z)) = z := by
  rw [modes, basis_project s h.valid.pos, state, angle_y, h.root hq]
  refine State.ext hq.symm rfl ?_ ?_
  · rw [State.v_mk, ← mul_assoc, ← sq, sign_sq, one_mul]
  · change m.reg z.theta * - -m.w z = _
    rw [neg_neg, h.interior.reg_mul_w h.valid.pos]

lemma Region.continuousAt_modes (h : Region s m z) : ContinuousAt (modes s m) z :=
  (project s m).continuous.continuousAt.comp
    ((continuousAt_const.sub State.continuous_theta.continuousAt).prodMk
      (Wedge.fix_left (h.valid.pos.analyticAt_w h.interior)).continuousAt.neg)

lemma Region.eventually (h : Region s m z) :
    ∀ᶠ z' in 𝓝 z, m.Valid z' → Region s m z' := by
  have hv : ContinuousAt (fun z : State => s.sign * z.v) z :=
    continuousAt_const.mul State.continuous_v.continuousAt
  filter_upwards [(m.isOpen_interior).mem_nhds h.interior,
    hv.eventually (lt_mem_nhds h.sign)] with _ hi hs hz using ⟨hz, hi, hs⟩

/-! ### Modal evolution -/

/-- Log R speed (negative log R on the far side). -/
def speed (s : ArmSide) (m : Wedge) (z : State) := m.rate z * (s.sign * z.v) / 2

lemma Region.speed_pos (h : Region s m z) : 0 < speed s m z :=
  half_pos (mul_pos (h.valid.rate_pos h.interior) h.sign)

lemma continuousAt_speed (s) (hm : m.Pos) (z : State) :
    ContinuousAt (fun p : Wedge × State => speed s p.1 p.2) (m, z) :=
  ((hm.analyticAt_rate _).continuousAt.mul
    (continuousAt_const.mul (State.continuous_v.continuousAt.comp continuousAt_snd))).div_const _

lemma Region.rhs (h : Region s m z) (hq : z.q = s.tag q) :
    (- (m.rate z * m.w z),
      - (m.rate z * (m.V' z.theta / m.star - z.v * m.w z) / 2)) =
      speed s m z • G s (m, q, y m z) := by
  rw [speed, G, angle_y, h.root hq]
  apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, y]
  · est [h.sign]
  · est [h.sign, sign_sq s]

lemma deriv_modes {t} (hz : m.Valid z) (h : Region s m (m.flow z t))
    (hq : (m.flow z t).q = s.tag q) :
    HasDerivAt (fun t => modes s m (m.flow z t))
      (speed s m (m.flow z t) • F s (m, q, modes s m (m.flow z t))) t := by
  have h' : HasDerivAt (fun t => y m (m.flow z t))
      (speed s m (m.flow z t) • G s (m, q, y m (m.flow z t))) t := by
    rw [← h.rhs hq]
    exact ((hz.hasDerivAt_theta_of_interior h.interior).const_sub _).prodMk
      (hz.hasDerivAt_w h.interior).neg
  change HasDerivAt _ (_ • project s m (G s
    (m, q, basis s m (project s m (y m (m.flow z t)))))) t
  rw [basis_project s hz.pos, ← map_smul]
  exact (project s m).hasFDerivAt.comp_hasDerivAt t h'

/-! ### Arm formula -/

variable (s)

abbrev Input := Wedge × Plane

def mode (m : Wedge) := (saddle s).param m

def coeff (x : Input) : Plane := basis s x.1 ((saddle s).coeff x)

def data (x : Input) : Data := (x.1, x.2.1, basis s x.1 (mode s x.1 x.2))

def arm (x : Input) := state s (data s x)

lemma data_coeff (x : Input) : data s x = (x.1, x.2.1, x.2.2 • coeff s x) :=
  Prod.ext rfl (Prod.ext rfl (map_smul (basis s x.1) x.2.2 ((saddle s).coeff x)))

lemma coeff_zero (hm : m.Pos) : coeff s (m, 0) = (1, a s m / 2) := by
  rw [coeff, (saddle s).coeff_zero hm]
  simp [basis_apply]

lemma analytic_coeff (hm : m.Pos) : AnalyticAt ℝ (coeff s) (m, 0) := by
  unfold coeff
  cd [analytic_basis s hm, (saddle s).coeff_analytic hm]

lemma mode_zero (m : Wedge) : mode s m 0 = 0 := zero_smul ℝ _

lemma data_zero (m : Wedge) : data s (m, 0) = (m, 0) := by
  rw [data_coeff]
  exact Prod.ext rfl (Prod.ext rfl (zero_smul ℝ _))

lemma analytic_data (hm : m.Pos) : AnalyticAt ℝ (data s) (m, 0) := by
  unfold data mode
  cd [analytic_basis s hm, (saddle s).param_analytic hm]

lemma arm_zero (hm : m.Pos) : arm s (m, 0) = m.euler s.sign := by
  rw [arm, data_zero, state_zero s hm]

lemma analytic_arm (hm : m.Pos) : AnalyticAt ℝ (arm s) (m, 0) :=
  (analytic_state s hm).comp_of_eq (analytic_data s hm) (data_zero s m)

lemma q_arm (x : Input) : (arm s x).q = s.tag x.2.1 := rfl

lemma theta_arm (x : Input) :
    (arm s x).theta = x.1.theta .A - x.2.2 * (coeff s x).1 := by
  rw [arm, data_coeff]; rfl

private lemma derivative_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : E × Plane → ℝ} {x} (ha : AnalyticAt ℝ C (x, 0)) (hp : 0 < C (x, 0)) :
    ∀ᶠ p : E × Plane in 𝓝 (x, 0), 0 < deriv (fun u => u * C (p.1, p.2.1, u)) p.2.2 := by
  let c (p : (E × ℝ) × ℝ) := C (p.1.1, p.1.2, p.2)
  have h : AnalyticAt ℝ c ((x, 0), 0) :=
    ha.comp_of_eq ((AnalyticAt.ngFst (AnalyticAt.ngFst analyticAt_id)).prod
      ((AnalyticAt.ngSnd (AnalyticAt.ngFst analyticAt_id)).prod (AnalyticAt.ngSnd analyticAt_id))) rfl
  have hd := (Wedge.partial_analytic ((AnalyticAt.ngSnd analyticAt_id).fun_mul h)).continuousAt
  have hd0 : 0 < deriv (fun u => u * c ((x, 0), u)) 0 := by
    have hc := (Wedge.fix_left h).differentiableAt
    rw [((hasDerivAt_id' (0 : ℝ)).fun_mul hc.hasDerivAt).deriv, one_mul, zero_mul, add_zero]
    exact hp
  have ht : Tendsto (fun p : E × Plane => ((p.1, p.2.1), p.2.2))
      (𝓝 (x, 0)) (𝓝 ((x, 0), 0)) :=
    (continuousAt_fst.prodMk continuousAt_snd.fst).prodMk continuousAt_snd.snd
  exact (hd.tendsto.comp ht).eventually (lt_mem_nhds hd0)

/-! ### Domain -/

/-- Uniform lower speed on arms at given masses. -/
def lower (m : Wedge) := speed s m (m.euler s.sign) / 2

lemma lower_pos (hm : m.Pos) : 0 < lower s m :=
  half_pos (region_euler s hm).speed_pos

lemma continuousAt_lower (hm : m.Pos) : ContinuousAt (lower s) m := by
  have h : ContinuousAt (fun m : Wedge => m.euler s.sign) m :=
    continuousAt_const.prodMk
      ((hm.analyticAt_theta _).continuousAt.prodMk continuousAt_const)
  have h' := (continuousAt_speed s hm (m.euler s.sign)).tendsto
  exact (h'.comp (continuousAt_id.prodMk_nhds h)).div_const _

structure Good (x : Input) : Prop where
  region : Region s x.1 (arm s x)
  analytic : AnalyticAt ℝ (arm s) x
  analyticCoeff : AnalyticAt ℝ (coeff s) x
  coeff_pos : 0 < (coeff s x).1 ∧ 0 < (coeff s x).2
  deriv_pos : 0 < deriv (fun B => B * (coeff s (x.1, x.2.1, B)).1) x.2.2
  lower_lt : lower s x.1 < speed s x.1 (arm s x)
  field : AnalyticAt ℝ (F s) (x.1, x.2.1, mode s x.1 x.2)
  ode : Dx x.2 (2 * x.2.1, a s x.1 * x.2.2) (mode s x.1)
    (F s (x.1, x.2.1, mode s x.1 x.2))

def Small (x : Input) := Local.Box (Good s) x

lemma eventually_lower (hm : m.Pos) :
    ∀ᶠ x : Input in 𝓝 (m, 0), lower s x.1 < speed s x.1 (arm s x) := by
  have h := (analytic_arm s hm).continuousAt.tendsto
  rw [arm_zero s hm] at h
  have h' := (continuousAt_speed s hm _).tendsto.comp (continuousAt_fst.prodMk_nhds h)
  have hf : Tendsto Prod.fst (𝓝 ((m, 0) : Input)) (𝓝 m) := continuousAt_fst
  exact ((continuousAt_lower s hm).tendsto.comp hf).eventually_lt h'
    (half_lt_self (region_euler s hm).speed_pos)

lemma small_zero (hm : m.Pos) : Small s (m, 0) := by
  apply Local.box_zero
  have hD := (analytic_data s hm).continuousAt.tendsto
  rw [data_zero] at hD
  have hc := analytic_coeff s hm
  have hc₁ : 0 < (coeff s (m, 0)).1 := by rw [coeff_zero s hm]; exact zero_lt_one
  have hc₂ : 0 < (coeff s (m, 0)).2 := by rw [coeff_zero s hm]; exact half_pos (a_pos s hm)
  have hv : Tendsto (fun x : Input => (x.1, x.2.1, mode s x.1 x.2)) (𝓝 (m, 0)) (𝓝 (m, 0)) := by
    have h : ContinuousAt (fun x : Input => mode s x.1 x.2) (m, 0) :=
      ((saddle s).param_analytic hm).continuousAt
    have ht : Tendsto _ _ (𝓝 (mode s m 0)) := h.tendsto
    rw [mode_zero] at ht
    exact continuousAt_fst.prodMk_nhds (continuousAt_snd.fst.prodMk_nhds ht)
  filter_upwards [hD.eventually (eventually_state s hm),
    (analytic_arm s hm).eventually_analyticAt, hc.eventually_analyticAt,
    hc.continuousAt.fst.eventually (lt_mem_nhds hc₁),
    hc.continuousAt.snd.eventually (lt_mem_nhds hc₂),
    derivative_pos (AnalyticAt.ngFst hc) hc₁, eventually_lower s hm,
    hv.eventually (analytic_F s hm).eventually_analyticAt, (saddle s).param_ode hm]
    with x hD ha hc h₁ h₂ hd hl hF ho
  exact ⟨hD, ha, hc, ⟨h₁, h₂⟩, hd, hl, hF, ho⟩

lemma isOpen_small : IsOpen {x | Small s x} := Local.isOpen_box

variable {s} {x : Input} {B : ℝ}

namespace Small

lemma eventually (h : Small s x) : ∀ᶠ y in 𝓝 x, Small s y :=
  (isOpen_small s).mem_nhds h

lemma good (h : Small s x) : Good s x := Local.Box.prop h

lemma region (h : Small s x) : Region s x.1 (arm s x) := h.good.region

lemma valid (h : Small s x) : x.1.Valid (arm s x) := h.region.valid

lemma pos (h : Small s x) : x.1.Pos := h.valid.pos

lemma mono (h : Small s x) (hq : |q| ≤ |x.2.1|) (hB : |B| ≤ |x.2.2|) :
    Small s (x.1, q, B) := Local.Box.mono2 h hq hB

lemma y_arm (h : Small s x) : y x.1 (arm s x) = (data s x).2.2 :=
  y_state s (x := data s x) h.region

lemma modes_arm (h : Small s x) :
    modes s x.1 (arm s x) = mode s x.1 x.2 := by
  rw [modes, h.y_arm]
  exact project_basis s h.pos _

lemma w_arm (h : Small s x) :
    x.1.w (arm s x) = -(x.2.2 * (coeff s x).2) := by
  have he := congrArg Prod.snd h.y_arm
  rw [data_coeff] at he
  exact neg_eq_iff_eq_neg.mp he

lemma theta_lt {B'} (h : Small s (m, q, B)) (h' : Small s (m, q, B')) (hB : B < B') :
    (arm s (m, q, B')).theta < (arm s (m, q, B)).theta := by
  let f u := u * (coeff s (m, q, u)).1
  have hd (u) (hu : u ∈ Icc B B') : 0 < deriv f u := by
    have hs : Small s (m, q, u) := by
      rcases le_total u 0 with hu0 | hu0
      · exact h.mono le_rfl (show |u| ≤ |B| by est [hu.1, hu0])
      · exact h'.mono le_rfl (show |u| ≤ |B'| by est [hu.2, hu0])
    exact hs.good.deriv_pos
  have hf : StrictMonoOn f (Icc B B') :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun u hu => (differentiableAt_of_deriv_ne_zero
        (hd u hu).ne').continuousAt.continuousWithinAt)
      (fun u hu => hd u (interior_subset hu))
  rw [theta_arm, theta_arm]
  exact sub_lt_sub_left (hf ⟨le_rfl, hB.le⟩ ⟨hB.le, le_rfl⟩ hB) _

end Small

lemma Region.eq_arm (h : Region s m z) (hq : z.q = s.tag q)
    (hy : mode s m (q, B) = modes s m z) :
    z = arm s (m, q, B) := by
  change z = state s (m, q, basis s m (mode s m (q, B)))
  rw [hy, h.recover hq]

def field (s : ArmSide) (m : Wedge) (u : ℝ × Plane) :=
  (2 * u.1, F s (m, u))

lemma deriv_pair {t} (hz : m.Valid z) (h : Region s m (m.flow z t))
    {Q : ℝ → ℝ} (hq : (m.flow z t).q = s.tag (Q t))
    (hQ : HasDerivAt Q (speed s m (m.flow z t) * (2 * Q t)) t) :
    HasDerivAt (fun t => (Q t, modes s m (m.flow z t)))
      (speed s m (m.flow z t) • field s m (Q t, modes s m (m.flow z t))) t :=
  hQ.prodMk (deriv_modes hz h hq)

private lemma deriv_q {t} (hz : m.Valid z)
    (hq : (m.flow z t).q = s.tag (m.flow z t).q) :
    HasDerivAt (fun t => (m.flow z t).q)
      (speed s m (m.flow z t) * (2 * (m.flow z t).q)) t := by
  suffices speed s m (m.flow z t) * (2 * (m.flow z t).q) =
      m.rate (m.flow z t) * (m.flow z t).v * (m.flow z t).q by
    rw [this]; exact hz.hasDerivAt_q t
  cases s
  · rw [speed, ArmSide.sign_near]; est
  · rw [hq, ArmSide.tag_far, mul_zero, mul_zero, mul_zero]

/-- Exhaustion of departing solutions, using the actual
positive signed-log-R speed as time-change factor. -/
lemma exhaust (s : ArmSide) (hz : m.Valid z) (hfar : s = .far → z.q = 0)
    (ht : Tendsto (m.flow z) atBot (𝓝 (m.euler s.sign))) :
    ∀ᶠ t in atBot, ∃ B, Small s (m, (m.flow z t).q, B) ∧
      m.flow z t = arm s (m, (m.flow z t).q, B) := by
  have hq (t) : (m.flow z t).q = s.tag (m.flow z t).q := by
    cases s
    · rfl
    · exact hz.q_flow_zero (hfar rfl) _
  have h0 := region_euler s hz.pos
  have hr : ∀ᶠ t in atBot, Region s m (m.flow z t) :=
    (ht.eventually h0.eventually).mono fun t h => h (hz.flow t)
  have hmodes := h0.continuousAt_modes.tendsto.comp ht
  rw [modes_euler] at hmodes
  have hQ : Tendsto (fun t => (m.flow z t).q) atBot (𝓝 0) :=
    State.continuous_q.continuousAt.tendsto.comp ht
  obtain ⟨B, hB, he⟩ := (saddle s).exhaust hz.pos (hQ.prodMk_nhds hmodes)
    (hr.mono fun t h => ⟨_, h.speed_pos.le, deriv_pair hz h (hq t) (deriv_q hz (hq t))⟩)
  filter_upwards [hr, he, (tendsto_const_nhds.prodMk_nhds (hQ.prodMk_nhds hB)).eventually
    (small_zero s hz.pos).eventually] with t hr he hs
  exact ⟨_, hs, hr.eq_arm (hq t) he⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Ejection

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Ejection
open Set Filter
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable (s : ArmSide) {m : Wedge}

/-! ### Local flow conjugacy with a variable speed -/

open scoped NNReal in
lemma ode_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {k : ℝ → ℝ} {u : ℝ} (hk : ContinuousAt k u)
    {f g : ℝ → E} {V : E → E}
    (hv : AnalyticAt ℝ V (g u))
    (hf : ∀ᶠ t in 𝓝 u, HasDerivAt f (k t • V (f t)) t)
    (hg : ∀ᶠ t in 𝓝 u, HasDerivAt g (k t • V (g t)) t)
    (he : f u = g u) : f =ᶠ[𝓝 u] g := by
  obtain ⟨K, U, hU, hL⟩ := hv.contDiffAt.exists_lipschitzOnWith
  obtain ⟨M, hM⟩ := exists_gt ‖k u‖₊
  have hf' := hf.self_of_nhds.continuousAt.tendsto
  rw [he] at hf'
  refine ODE_solution_unique_of_eventually (v := fun t x => k t • V x)
    (s := fun _ => U) (K := M * K) ?_ (hf.and (hf'.eventually hU))
    (hg.and (hg.self_of_nhds.continuousAt.eventually hU)) he
  filter_upwards [hk.nnnorm.eventually (gt_mem_nhds hM)] with t ht
  exact ((lipschitzWith_smul (k t)).weaken ht.le).comp_lipschitzOnWith hL

def lifted (m : Wedge) (p : Plane) : ℝ × Plane := (p.1, mode s m p)

def linear (m : Wedge) (p : Plane) : Plane := (2 * p.1, a s m * p.2)

variable {s} {z : State} {u : ℝ}

lemma analytic_field {p : Plane} (h : Small s (m, p)) :
    AnalyticAt ℝ (field s m) (lifted s m p) := by
  have hf := h.good.field.comp_of_eq
    (analyticAt_const.prod (analyticAt_id (z := lifted s m p))) rfl
  exact (analyticAt_const.fun_mul (AnalyticAt.ngFst analyticAt_id)).prod hf

lemma deriv_lifted {p : ℝ → Plane} {k : ℝ} (h : Small s (m, p u))
    (hp : HasDerivAt p (k • linear s m (p u)) u) :
    HasDerivAt (fun t => lifted s m (p t)) (k • field s m (lifted s m (p u))) u := by
  have hd : Dx (p u) (linear s m (p u)) (lifted s m) (field s m (lifted s m (p u))) :=
    (Dx.id ..).fst.prodMk h.good.ode
  rw [← hd.eq, ← map_smul]
  exact hd.diff.hasFDerivAt.comp_hasDerivAt u hp

/-- Given linear motion scaled by actual trajectory speed, equality at
one small point propagates to a neighborhood in time. -/
lemma propagate {p : ℝ → Plane} (hz : m.Valid z) (h : Small s (m, p u))
    (hp : ∀ t, HasDerivAt p (speed s m (m.flow z t) • linear s m (p t)) t)
    (hq : ∀ t, (m.flow z t).q = s.tag (p t).1)
    (he : m.flow z u = arm s (m, p u)) :
    ∀ᶠ t in 𝓝 u, m.flow z t = arm s (m, p t) := by
  have hfl := hz.continuous_flow.continuousAt (x := u)
  have hk : ContinuousAt (fun t => speed s m (m.flow z t)) u :=
    without_expected_type
      (continuousAt_speed s hz.pos (m.flow z u)).tendsto.comp
        (tendsto_const_nhds.prodMk_nhds hfl)
  have hs := (tendsto_const_nhds.prodMk_nhds (hp u).continuousAt).eventually h.eventually
  have hr : Region s m (m.flow z u) := by rw [he]; exact h.region
  have hreg := (hfl.eventually hr.eventually).mono fun t h => h (hz.flow t)
  have hy : (fun t => ((p t).1, modes s m (m.flow z t))) =ᶠ[𝓝 u]
      fun t => lifted s m (p t) :=
    ode_unique (g := fun t => lifted s m (p t)) hk (analytic_field h)
      (hreg.mono fun t h => deriv_pair (Q := fun t => (p t).1) hz h (hq t) (hp t).fst)
      (hs.mono fun t h => deriv_lifted h (hp t))
      (by rw [he]; exact Prod.ext rfl h.modes_arm)
  filter_upwards [hy, hreg] with t hy hr
  exact hr.eq_arm (hq t) (congrArg Prod.snd hy.symm)

/-! ### Following an arm

Fix an arm starting point. Let `r t` denote the square root radius
multiplier (inverse for far arm). The predicted input uses r to
scale the starting input. Our goal is to show that r remains ≤ 1
for negative times, and that actual trajectory equals arm at the
predicted input.
-/

variable (s)

def traj (x : Input) := x.1.flow (arm s x)

def r (x : Input) (t : ℝ) := s.factor (x.1.R (arm s x) t)

def scale (x : Input) (ρ : ℝ) : Plane :=
  (x.2.1 * ρ ^ 2, x.2.2 * ρ ^ a s x.1)

def predict (x : Input) (t : ℝ) := scale s x (r s x t)

def Matches (x : Input) (t : ℝ) : Prop :=
  r s x t ≤ 1 ∧ traj s x t = arm s (x.1, predict s x t)

lemma r_pos (x t) : 0 < r s x t := s.factor_pos (x.1.R_pos ..)

lemma r_zero (x) : r s x 0 = 1 := by
  rw [r, Wedge.R_zero]
  cases s
  · rfl
  · exact inv_one

lemma matches_zero (x) : Matches s x 0 := by
  refine ⟨(r_zero s x).le, ?_⟩
  rw [traj, Wedge.flow_zero, predict, r_zero]
  simp only [scale, one_pow, Real.one_rpow, mul_one]

namespace Small

variable {s} {x : Input}

lemma r_deriv (h : Small s x) (t) :
    HasDerivAt (r s x) (speed s x.1 (traj s x t) * r s x t) t := by
  have hR := h.valid.hasDerivAt_R t
  unfold speed traj r
  have hp := x.1.R_pos (arm s x) t
  cases s <;> simp only [ArmSide.sign, ArmSide.factor]
  · exact hR.congr_deriv (by est)
  · exact (hR.inv hp.ne').congr_deriv (by est [hp])

lemma predict_deriv (h : Small s x) (t) :
    HasDerivAt (predict s x)
      (speed s x.1 (traj s x t) • linear s x.1 (predict s x t)) t := by
  have hr := h.r_deriv t
  have hp := r_pos s x t
  refine (((hr.fun_pow 2).const_mul x.2.1).prodMk
    ((hr.rpow_const (p := a s x.1) (Or.inl hp.ne')).const_mul x.2.2)).congr_deriv ?_
  apply Prod.ext <;>
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, linear, predict, scale]
  · norm_num
    est
  · rw [Real.rpow_sub_one hp.ne']; est [hp]

lemma q_traj (h : Small s x) (t) :
    (traj s x t).q = s.tag (predict s x t).1 := by
  rw [traj, h.valid.q_flow, q_arm]
  cases s
  · rfl
  · exact zero_mul _

lemma predict_small (h : Small s x) (hle : r s x u ≤ 1) :
    Small s (x.1, predict s x u) := by
  have hr := r_pos s x u
  unfold predict scale
  apply h.mono
  · rw [abs_mul, abs_of_nonneg (sq_nonneg (r s x u))]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hr.le hle)
  · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.le _)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (Real.rpow_le_one hr.le hle (a_pos s h.pos).le)

lemma lt_speed (h : Small s x) (hm : Matches s x u) :
    lower s x.1 < speed s x.1 (traj s x u) := by
  rw [hm.2]
  exact (h.predict_small hm.1).good.lower_lt

lemma r_deriv_pos (h : Small s x) (hm : Matches s x u) : 0 < deriv (r s x) u := by
  rw [(h.r_deriv u).deriv]
  exact mul_pos ((lower_pos s h.pos).trans (h.lt_speed hm)) (r_pos ..)

lemma continuous_r (h : Small s x) : Continuous (r s x) :=
  continuous_iff_continuousAt.mpr fun t => (h.r_deriv t).continuousAt

lemma isClosed_matches (h : Small s x) : IsClosed {t | Matches s x t} := by
  have hc := isClosed_le h.continuous_r (continuous_const (y := 1))
  refine hc.isClosed_eq (f := traj s x) h.valid.continuous_flow.continuousOn
    (g := fun t => arm s (x.1, predict s x t)) ?_
  intro t ht
  have ha := (h.predict_small ht).good.analytic.continuousAt.tendsto
  have hg := ha.comp (tendsto_const_nhds.prodMk_nhds (h.predict_deriv t).continuousAt)
  exact hg.mono_left nhdsWithin_le_nhds

lemma left_lt {r : ℝ → ℝ} (h : 0 < deriv r u) : ∀ᶠ t in 𝓝[<] u, r t < r u := by
  have hd := hasDerivAt_iff_tendsto_slope.mp (differentiableAt_of_deriv_ne_zero h.ne').hasDerivAt
  filter_upwards [(hd.mono_left (nhdsLT_le_nhdsNE _)).eventually (lt_mem_nhds h),
    self_mem_nhdsWithin] with t hd ht
  change 0 < slope r u t at hd
  change t < u at ht
  rw [slope_def_field] at hd
  est [hd, ht]

lemma matches_left (h : Small s x) (hm : Matches s x u) :
    ∀ᶠ t in 𝓝[<] u, Matches s x t := by
  have he := propagate h.valid (h.predict_small hm.1) h.predict_deriv h.q_traj hm.2
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, left_lt (h.r_deriv_pos hm)] with t he hr
  exact ⟨hr.le.trans hm.1, he⟩

lemma match_nonpos (h : Small s x) (hu : u ≤ 0) : Matches s x u := by
  refine (h.isClosed_matches.inter isClosed_Icc).mem_of_ge_of_forall_exists_lt
    (matches_zero s x) hu ?_
  rintro t ⟨hm, hut, -⟩
  exact ((h.matches_left hm).and (Ico_mem_nhdsLT hut)).exists

lemma strictMonoOn_r (h : Small s x) : StrictMonoOn (r s x) (Iic 0) :=
  strictMonoOn_of_deriv_pos (convex_Iic _)
    h.continuous_r.continuousOn fun _ ht =>
      h.r_deriv_pos (h.match_nonpos (mem_Iic.mp (interior_subset ht)))

lemma limit_r (h : Small s x) : Tendsto (r s x) atBot (𝓝 0) := by
  let c := lower s x.1
  let f t := Real.log (r s x t) - c * t
  have hd (t) : HasDerivAt f (speed s x.1 (traj s x t) - c) t :=
    (((h.r_deriv t).log (r_pos ..).ne').sub ((hasDerivAt_id' t).const_mul c)).congr_deriv
      (by rw [mul_div_cancel_right₀ _ (r_pos ..).ne', mul_one])
  have hf : StrictMonoOn f (Iic 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t ht => ?_)
    rw [(hd t).deriv]
    exact sub_pos.mpr (h.lt_speed (h.match_nonpos (mem_Iic.mp (interior_subset ht))))
  have hexp : Tendsto (fun t => Real.exp (c * t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (lower_pos s h.pos))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (.of_forall fun _ => (r_pos ..).le) ?_
  filter_upwards [eventually_le_atBot 0] with t ht
  have ht' := hf.monotoneOn ht self_mem_Iic ht
  have hz : f 0 = 0 := by simp only [f, r_zero, Real.log_one, mul_zero, sub_zero]
  exact (Real.log_le_iff_le_exp (r_pos ..)).mp (sub_nonpos.mp (ht'.trans_eq hz))

lemma limit_predict (h : Small s x) : Tendsto (predict s x) atBot (𝓝 0) := by
  have ha := a_pos s h.pos
  refine Tendsto.prodMk_nhds ?_ ?_
  · have h' := (h.limit_r.pow 2).const_mul x.2.1
    rw [zero_pow (by decide), mul_zero] at h'
    exact h'
  · have h' := (h.limit_r.rpow_const (.inr ha.le)).const_mul x.2.2
    rw [Real.zero_rpow ha.ne', mul_zero] at h'
    exact h'

lemma limit_traj (h : Small s x) :
    Tendsto (traj s x) atBot (𝓝 (x.1.euler s.sign)) := by
  have ha := (analytic_arm s h.pos).continuousAt.tendsto
  rw [arm_zero s h.pos] at ha
  exact (ha.comp (tendsto_const_nhds.prodMk_nhds h.limit_predict)).congr'
    ((eventually_le_atBot 0).mono fun _ ht => (h.match_nonpos ht).2.symm)

end Small

/-! ### Hitting time -/

def time (s : ArmSide) (x : Input) (ρ : ℝ) :=
  Classical.epsilon fun t => t ≤ 0 ∧ r s x t = ρ

namespace Small

variable {s} {x : Input} {ρ : ℝ}

lemma hit (h : Small s x) (hρ : ρ ∈ Ioc 0 1) :
    time s x ρ ≤ 0 ∧ r s x (time s x ρ) = ρ := by
  obtain ⟨t, ht, ht'⟩ := ((eventually_le_atBot 0).and
    (h.limit_r.eventually (gt_mem_nhds hρ.1))).exists
  change r s x t < ρ at ht'
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc ht h.continuous_r.continuousOn
    (show ρ ∈ _ from ⟨ht'.le, by rw [r_zero]; exact hρ.2⟩)
  exact Classical.epsilon_spec (show ∃ t, t ≤ 0 ∧ r s x t = ρ from ⟨u, hu.2, he⟩)

lemma time_one (h : Small s x) : time s x 1 = 0 := by
  have ht := h.hit ⟨zero_lt_one, le_rfl⟩
  exact h.strictMonoOn_r.injOn ht.1 self_mem_Iic (ht.2.trans (r_zero ..).symm)

lemma time_neg (h : Small s x) (hρ : ρ ∈ Ioo 0 1) : time s x ρ < 0 := by
  obtain ⟨ht, he⟩ := h.hit ⟨hρ.1, hρ.2.le⟩
  refine ht.lt_of_ne (fun hz => hρ.2.ne ?_)
  rw [← he, hz, r_zero]

lemma lt_time (h : Small s x) (hρ : ρ ∈ Ioc 0 1) (hu : u ≤ 0) :
    u < time s x ρ ↔ r s x u < ρ := by
  rw [← h.strictMonoOn_r.lt_iff_lt hu (h.hit hρ).1, (h.hit hρ).2]

lemma time_lt (h : Small s x) (hρ : ρ ∈ Ioc 0 1) (hu : u ≤ 0) :
    time s x ρ < u ↔ ρ < r s x u := by
  rw [← h.strictMonoOn_r.lt_iff_lt (h.hit hρ).1 hu, (h.hit hρ).2]

lemma continuousAt_r (h : Small s x) (t) : ContinuousAt (fun x => r s x t) x := by
  have hR := h.valid.tendsto_R continuousAt_fst h.good.analytic.continuousAt
    (tendsto_const_nhds (x := t))
  cases s
  · exact hR
  · exact hR.inv₀ (x.1.R_pos ..).ne'

end Small

lemma continuous_time :
    ContinuousOn (fun p : Input × ℝ => time s p.1 p.2) ({x | Small s x} ×ˢ Ioc 0 1) := by
  rintro ⟨x, ρ⟩ ⟨hx, hρ⟩
  change Small s x at hx
  let l := 𝓝[{x | Small s x} ×ˢ Ioc 0 1] (x, ρ)
  have hl : ∀ᶠ p in l, Small s p.1 ∧ p.2 ∈ Ioc 0 1 := self_mem_nhdsWithin
  have h₂ : Tendsto Prod.snd l (𝓝 ρ) := continuousAt_snd.continuousWithinAt
  have hr (t) : Tendsto (fun p => r s p.1 t) l (𝓝 (r s x t)) :=
    (hx.continuousAt_r t).tendsto.comp
      (show Tendsto Prod.fst l (𝓝 x) from continuousAt_fst.continuousWithinAt)
  refine tendsto_order.2 ⟨fun u hu => ?_, fun u hu => ?_⟩
  · have hle := hu.le.trans (hx.hit hρ).1
    filter_upwards [hl, (hr u).eventually_lt h₂ ((hx.lt_time hρ hle).mp hu)] with p hp he
    exact (hp.1.lt_time hp.2 hle).mpr he
  · rcases le_or_gt u 0 with hle | hgt
    · filter_upwards [hl, h₂.eventually_lt (hr u) ((hx.time_lt hρ hle).mp hu)] with p hp he
      exact (hp.1.time_lt hp.2 hle).mpr he
    · exact hl.mono fun _ hp => (hp.1.hit hp.2).1.trans_lt hgt

/-! ### The ejection lemma -/

def candidate : ArmData where
  Small s m q B := Small s (m, q, B)
  arm s m q B := arm s (m, q, B)
  coeff s m q B := coeff s (m, q, B)
  time s m q B := time s (m, q, B)

lemma candidate_spec : ArmSpec candidate where
  p_gt := p_gt
  zero := small_zero
  open_small := isOpen_small
  mono h := Small.mono h
  analytic h := (Small.good h).analytic
  analytic_coeff h := (Small.good h).analyticCoeff
  valid h := Small.valid h
  interior h := (Small.region h).interior
  q_eq _ := rfl
  v_sign h := (Small.region h).sign
  theta_eq {s m q B} _ := theta_arm s (m, q, B)
  w_eq h := Small.w_arm h
  coeff_pos h := (Small.good h).coeff_pos
  theta_lt := Small.theta_lt
  arm_zero := arm_zero
  coeff_zero := coeff_zero
  factor_le h ht := (Small.match_nonpos h ht).1
  factor_limit h := Small.limit_r h
  flow h ht := (Small.match_nonpos h ht).2
  flow_limit h := without_expected_type Small.limit_traj h
  exhaust s := exhaust s
  time_one h := Small.time_one h
  time_neg h := Small.time_neg h
  factor_time h hr := (Small.hit h hr).2
  continuous_time := continuous_time

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Ejection

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

/-- Local collinear Euler departures (both ends) have a normalized
analytic amplitude conjugacy. -/
public theorem ejectionSpec : EjectionSpec :=
  ejectionSpec_of_exists ⟨_, Ejection.candidate_spec⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
