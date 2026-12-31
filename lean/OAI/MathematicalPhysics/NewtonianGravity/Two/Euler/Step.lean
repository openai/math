module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.RadialSpec

import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Local
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Conjugacy
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Physical
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Physical
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.Orthogonal
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Planar
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Minimum
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Dilation
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Hom.HGProofs
import OAI.MathematicalPhysics.NewtonianGravity.Slice

/-!
## Euler arm on the planar cuts

We place local ejection data on a cut of scale ρ at
physical energy h. We use scaled parameters
`(H,B) = (h ρ², a ρ^(p−1))`, where a is the ejection amplitude:
the coefficient of the angular growing mode.

On the cut, the square root of the mass radius has the form `ρ t`,
where the factor `t` is close to one. We first solve for `t` analytically
in the scaled parameters (scalar implicit function theorem).
This gives formulas for the cut coordinates from those of the
wedge arm. We check the mode derivative in these coordinates,
and that the physical matching is exact; so the wedge description
and planar passage machinery apply simultaneously.

We also collect results on physical duration along the arm in
the wedge parametrization by square root mass radius.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

open Triple Filter Set Real
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox

/-! ### Positive passage between mass radii -/

namespace Wedge

variable {m : Wedge} {R h a r : ℝ}

/-- Elapsed physical time on the arm from square root radius r to R,
used with `0 < r < R` and small arm datum at R. -/
def duration (m : Wedge) (R h a r : ℝ) : ℝ :=
  -m.clock R (m.armOut R h a)
    (arms.time .near m (h * R ^ 2) (a * R ^ (m.p - 1)) (r / R))

lemma between (hx : arms.Small .near m (h * R ^ 2) (a * R ^ (m.p - 1)))
    (hr : r ∈ Ioo 0 R) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ => m.duration R p.1 p.2.1 p.2.2) (h, a, r) ∧
    0 < m.duration R h a r ∧
    Pass m h (m.toPhys r (m.armOut r h a)) (m.toPhys R (m.armOut R h a)) (m.duration R h a r) := by
  have hR := hr.1.trans hr.2
  have hv : m.Valid (m.armOut R h a) := ejectionSpec.valid hx
  have hj : r / R ∈ Ioo 0 1 := ⟨div_pos hr.1 hR, (div_lt_one hR).mpr hr.2⟩
  refine ⟨?_, ?_, ?_⟩
  · have hx' := ejectionSpec.eventually_small hx
    have ht := (ejectionSpec.continuous_time .near).continuousAt
      (prod_mem_nhds hx' (Ioc_mem_nhds hj.1 hj.2))
    have hu : ContinuousAt (fun p : ℝ × ℝ × ℝ => (m, p.1 * R ^ 2, p.2.1 * R ^ (m.p - 1)))
        (h, a, r) :=
      continuousAt_const.prodMk ((continuousAt_fst.mul_const _).prodMk
        (continuousAt_snd.fst.mul_const _))
    exact (tendsto_const_nhds.mul (hv.tendsto_T tendsto_const_nhds
      ((ejectionSpec.analytic hx).continuousAt.tendsto.comp hu)
      (ht.tendsto.comp (hu.prodMk (continuousAt_snd.snd.div_const R))))).neg
  · exact neg_pos.mpr ((hv.strictMono_clock hR (ejectionSpec.time_neg hx hj)).trans_eq
      (clock_zero ..))
  · refine Pass.symm ((physicalSpec.pass_iff hv hR (ejectionSpec.q_eq hx)).mpr ⟨_, ?_, rfl⟩)
    have hi := Ioo_subset_Ioc_self hj
    have hf := ejectionSpec.factor_time hx hi
    rw [ArmSide.factor_near] at hf
    have he := mul_div_cancel₀ r hR.ne'
    rw [along, armOut, armOut, hf, ejectionSpec.flow_time hx hi, mul_assoc h,
      ← mul_pow, ArmSide.growth_near, mul_assoc a, ← mul_rpow hR.le hi.1.le, he]

/-- No nonzero period on the parabolic homothety. -/
lemma duration_no_period (hm : m.Pos) (hr : 0 < r) {t}
    (p : Pass m 0 (m.toPhys r (m.armOut r 0 0)) (m.toPhys r (m.armOut r 0 0)) t) :
    t = 0 := by
  rw [armOut, zero_mul, zero_mul, ejectionSpec.arm_zero _ hm, ArmSide.sign_near] at p
  have hv := hm.valid_euler (one_pow 2)
  have hi := hm.interior_euler 1
  obtain ⟨hd, he⟩ := physicalSpec.ord .A hv hr hi
  nth_rw 2 [he] at p
  obtain ⟨s, -, h, rfl⟩ :=
    (physicalSpec.pass_ord .A hv hr (by rw [q_euler, zero_mul])).mp ⟨hd, p⟩
  have hmono : StrictMono (m.R (m.euler 1)) := by
    refine strictMono_of_deriv_pos fun t => ?_
    rw [(hv.hasDerivAt_R t).deriv, hm.flow_euler (one_pow _), v_euler, mul_one]
    exact div_pos (mul_pos (hv.rate_pos hi) (R_pos ..)) zero_lt_two
  have haxis : axis 2 0 ≠ 0 := norm_pos_iff.mp (by rw [norm_axis (by decide)]; exact one_pos)
  rw [hm.flow_euler (one_pow _), ordinary, ordinary] at h
  have h' := smul_left_injective ℝ haxis (congrArg Prod.fst (congrArg Prod.fst h))
  rw [mul_comm r, x_mul] at h'
  have hs : s = 0 := by
    apply hmono.injective
    rw [R_zero, ← sq_eq_sq₀ (R_pos ..).le zero_le_one]
    vector [h', hv.x_pos hr .A]
  rw [hs, clock_zero]

end Wedge

namespace Construction

/-! ### Conversion formula

Suppose the angle is `δ` relative to the central axis (thus `θ*−θ`),
angular velocity (McGehee units) is `u` (thus `−w`), and `t` is the
square root radius divided by cut scale.
-/

variable {m : Wedge}

/-- Cut coordinates. -/
def point (m : Wedge) (s : Side) (t δ u v : ℝ) : W :=
  (0, (t ^ 2 * sin δ, s.time (m.frame.b / t * (v * sin δ + u * cos δ))))

lemma point_flip (m : Wedge) (s : Side) (t δ u v) :
    point m s.flip t δ u v = (point m s t δ u v).rev := by
  have h (x) : s.flip.time x = -s.time x := by cases s; rfl; exact (neg_neg _).symm
  exact Prod.ext (Prod.ext rfl neg_zero.symm) (Prod.ext rfl (h _))

local notation "axisX" => axis 2 0

lemma pull (m : Wedge) (x y : ℝ) :
    m.frame.pull (x • axisX, y • axisX) =
      (↑(x * cos (m.theta .B) + y * sin (m.theta .B)),
       ↑(y * cos (m.theta .B) - x * sin (m.theta .B))) := by
  have h : cart.symm axisX = 1 := by
    apply Complex.ext
    · rw [cart_re, axis_apply, ite_eq_left (by decide), Complex.one_re]
    · rw [cart_im, axis_apply, ite_eq_right (by decide), Complex.one_im]
  rw [PFrame.pull_apply, cartQ_symm_apply, map_smul, map_smul, h, Wedge.frame, herm, herm]
  dsimp only
  vector

lemma hit {ρ h t δ u : ℝ} {z : State} (hz : m.Valid z) (hi : m.Interior z)
    (hr : 0 < ρ) (ht : 0 < t) (hq : z.q = h * (ρ * t) ^ 2)
    (hd : z.theta = m.theta .A - δ) (hw : m.w z = -u)
    (hc : t ^ 2 * cos δ = 1) (hp : 0 < z.v * cos δ - u * sin δ) :
    m.frame.On ρ h 0 (point m .future t δ u z.v) ∧
    m.frame.slice .future ρ h (0, point m .future t δ u z.v) = m.toPhys (ρ * t) z := by
  have hf := frameSpec.frame hz.pos
  have hrt := mul_pos hr ht
  obtain ⟨hm, he⟩ := physicalSpec.ord .B hz hrt hi
  have hH := hz.ordinary_energy .B hrt hi
  rw [hq, mul_div_cancel_right₀ _ (pow_ne_zero _ hrt.ne')] at hH
  have hδ : δ = m.ang .B z.theta - m.theta .B := by
    rw [hd, ← m.ang_theta .B, Wedge.ang_B, Wedge.ang_B]
    vector
  have hcos := (congrArg cos hδ).trans (cos_sub ..)
  have hsin := (congrArg sin hδ).trans (sin_sub ..)
  have hv : m.frame.pull (m.ordinary .B (ρ * t) z).2 =
      (m.frame.b / (ρ * t)) •
        ((↑(z.v * cos δ - u * sin δ), ↑(z.v * sin δ + u * cos δ)) : ℂ × ℂ) := by
    rw [Wedge.ordinary, pull, hz.x'_polar, Wedge.y', hw, Wall.sgn_B,
        frameSpec.b_eq hz.pos, hcos, hsin]
    vector
  suffices m.frame.On ρ h 0 (point m .future t δ u z.v) ∧
      m.frame.cut .future ρ h 0 (point m .future t δ u z.v) = m.ordinary .B (ρ * t) z by
    rw [he, PFrame.slice, this.2]
    exact ⟨this.1, (Split.ord_A hz.pos _).symm⟩
  refine hf.hit hr hm hH ?_ ?_ ?_ ?_
  · apply congrArg (fun j : Biv 2 => j 0) (a₂ := 0)
    rw [Wedge.ordinary, J]
    vector [wedge_self axisX]
  · rw [Wedge.ordinary, pull, Wedge.x, Wedge.y, point, W.w]
    vector [hcos, hsin, hc]
  · rw [hv, point, W.p, Side.time_future]
    vector
  · rw [hv, Prod.smul_fst, Complex.smul_re, Complex.ofReal_re]
    exact mul_pos (div_pos hf.b_pos hrt) hp

/-! ### Solving for the radius factor -/

variable (m)

/-- Scaling the energy and amplitude pair when moving from a cut
to square root radius `t` times the cut scale. -/
def y (x : Pair) (t : ℝ) : Pair :=
  (x.1 * t ^ 2, x.2 * t ^ (m.p - 1))

/-- Wedge arm data: radial v, and angular factors for δ and u. -/
def coeff (x : Pair) (t : ℝ) : ℝ × Pair :=
  let w := y m x t
  ((arms.arm .near m w.1 w.2).v, t ^ (m.p - 1) • arms.coeff .near m w.1 w.2)

/-- Factor fixed-point RHS. -/
def update (p : Pair × ℝ) : ℝ :=
  (√(cos (p.1.2 * (coeff m p.1 p.2).2.1)))⁻¹

def factor : Pair → ℝ :=
  Local.choose (fun p => p.2 = update m p) (fun _ => 1)

lemma update_zero (H t) : update m ((H, 0), t) = 1 := by
  rw [update, zero_mul, cos_zero, sqrt_one, inv_one]

lemma y_one (x) : y m x 1 = x := by
  rw [y, one_pow, one_rpow, mul_one, mul_one]

lemma analytic_y : AnalyticAt ℝ (Function.uncurry (y m)) ((0, 0), 1) := by
  unfold Function.uncurry y
  cd
  exact one_ne_zero

variable {m}

lemma analytic_coeff (hm : m.Pos) :
    AnalyticAt ℝ (fun p => coeff m p.1 p.2) ((0, 0), 1) := by
  have hz := ejectionSpec.zero .near hm
  unfold coeff State.v
  cd [analytic_y m, ejectionSpec.analytic hz, ejectionSpec.analytic_coeff hz]
  · rw [y_one]
  · exact one_ne_zero

lemma branch (hm : m.Pos) :
    Local.Branch (fun p => p.2 = update m p) (factor m) (0, 0) 1 := by
  refine Local.branch_fixed ?_ (update_zero m 0)
  unfold update
  cd [analytic_coeff hm] <;> simp

/-! ### The resulting cut coordinates, and mode derivative -/

def data (m : Wedge) (x : Pair) := coeff m x (factor m x)

def angle (m : Wedge) (x : Pair) : ℝ := x.2 * (data m x).2.1

def speed (m : Wedge) (x : Pair) : ℝ := x.2 * (data m x).2.2

def v (m : Wedge) (x : Pair) : ℝ := (data m x).1

def arm (s : Side) (m : Wedge) (x : Pair) : W :=
  point m s (factor m x) (angle m x) (speed m x) (v m x)

lemma arm_zero (s : Side) (m : Wedge) (H) : arm s m (H, 0) = 0 := by
  rw [arm, angle, speed, zero_mul, zero_mul, point, sin_zero]
  cases s
  · rw [Side.time_future]; vector
  · rw [Side.time_past]; vector

lemma time_eq (s : Side) (t) : s.time t = s.time 1 * t := by
  cases s
  · exact (one_mul _).symm
  · exact (neg_one_mul _).symm

lemma point_eq (s t δ u v) :
    point m s t δ u v =
      (0, (t ^ 2 * sin δ, s.time 1 * (m.frame.b / t * (v * sin δ + u * cos δ)))) := by
  rw [point, time_eq]

section

variable (hm : m.Pos)
include hm

lemma analytic_data : AnalyticAt ℝ (data m) (0, 0) := by
  have h := branch hm
  unfold data
  cd [analytic_coeff hm, h.analytic]
  rw [h.eq]

lemma data_zero : data m (0, 0) = (1, 1, (m.p - 1) / 2) := by
  rw [data, (branch hm).eq, coeff, y_one, ejectionSpec.arm_zero _ hm,
    ejectionSpec.coeff_zero _ hm, one_rpow, one_smul]
  rfl

lemma analytic_arm (s) : AnalyticAt ℝ (arm s m) (0, 0) := by
  have h := branch hm
  unfold arm angle speed v
  simp only [point_eq]
  cd [analytic_data hm, h.analytic]
  exact h.eq.symm ▸ one_ne_zero

lemma mode (s : Side) :
    HasDerivAt (fun B => arm s m (0, B))
      ((0, (1, s.time (m.frame.b * (m.p + 1) / 2))) : W) 0 := by
  have h := branch hm
  rw [time_eq]
  unfold arm angle speed v
  simp only [point_eq]
  cd [analytic_data hm, h.analytic]
  · exact h.eq.symm ▸ one_ne_zero
  · rw [zero_mul, cos_zero, sin_zero, data_zero hm, h.eq]
    vector

lemma regular (s) :
    ∀ᶠ x in 𝓝 (0, 0), AnalyticAt ℝ (arm s m) x ∧ fderiv ℝ (arm s m) x (0, 1) ≠ 0 := by
  have ha := analytic_arm hm s
  have hd : AnalyticAt ℝ (fun x => fderiv ℝ (arm s m) x (0, 1)) (0, 0) := by cd [ha]
  refine ha.eventually_analyticAt.and (hd.continuousAt.eventually_ne ?_)
  have e := (mode hm s).deriv
  fd [ha] at e
  rw [e]
  exact fun h => one_ne_zero (congrArg Prod.fst (congrArg Prod.snd h))

end

/-! ### Domain and matching -/

def outward (m : Wedge) (x : Pair) : ℝ :=
  v m x * cos (angle m x) - speed m x * sin (angle m x)

structure Good (m : Wedge) (x : Pair) : Prop where
  pos : m.Pos
  bound : factor m x ∈ Ioo 0 2
  analytic : AnalyticAt ℝ (factor m) x
  solves : factor m x = update m (x, factor m x)
  regular (s) : AnalyticAt ℝ (arm s m) x ∧ fderiv ℝ (arm s m) x (0, 1) ≠ 0
  outward : 0 < outward m x
  small : arms.Small .near m (y m x (factor m x)).1 (y m x (factor m x)).2

lemma eventually_good (hm : m.Pos) : ∀ᶠ x in 𝓝 (0, 0), Good m x := by
  have h := branch hm
  have hq : AnalyticAt ℝ (outward m) (0, 0) := by
    unfold outward angle speed v
    cd [analytic_data hm]
  have hq' : 0 < outward m (0, 0) := by simp [outward, v, angle, data_zero hm]
  have hy : Tendsto (fun x => y m x (factor m x)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    have hy := (analytic_y m).continuousAt.tendsto
    rw [Function.uncurry_apply_pair, y_one] at hy
    exact hy.comp (tendsto_id.prodMk_nhds h.tendsto)
  have hs := (tendsto_const_nhds.prodMk_nhds hy).eventually
    (ejectionSpec.eventually_small (ejectionSpec.zero .near hm))
  filter_upwards [h.tendsto.eventually (Ioo_mem_nhds one_pos one_lt_two),
    h.analytic.eventually_analyticAt, h.solves, regular hm .future, regular hm .past,
    hq.continuousAt.eventually (lt_mem_nhds hq'), hs]
    with x hb ha he hf hp ho hs
  exact ⟨hm, hb, ha, he, fun s => by cases s; exact hf; exact hp, ho, hs⟩

lemma Good.equation {x} (h : Good m x) : factor m x ^ 2 * cos (angle m x) = 1 := by
  have he : factor m x = (√(cos (angle m x)))⁻¹ := h.solves
  have hp := he ▸ h.bound.1
  have hc := sqrt_pos.mp (inv_pos.mp hp)
  rw [he, inv_pow, sq_sqrt hc.le, inv_mul_cancel₀ hc.ne']

def cuts : ArmCuts where
  Small m H B := ∀ᶠ x in 𝓝 (H, B), Good m x
  arm s m H B := arm s m (H, B)
  factor m H B := factor m (H, B)

lemma good {H B} (h : cuts.Small m H B) : Good m (H, B) :=
  Eventually.self_of_nhds h

lemma open_small (m) : IsOpen {x : Pair | cuts.Small m x.1 x.2} :=
  isOpen_iff_mem_nhds.mpr fun _ hx => eventually_eventually_nhds.mpr hx

variable {ρ h a : ℝ}

lemma matching (hx : cuts.SmallAt m ρ h a) :
    let R := cuts.rmass m ρ h a
    arms.Small .near m (h * R ^ 2) (a * R ^ (m.p - 1)) ∧
    m.frame.On ρ h 0 (cuts.armAt .future m ρ h a) ∧
    m.frame.slice .future ρ h (0, cuts.armAt .future m ρ h a) =
      m.toPhys R (m.armOut R h a) := by
  intro R
  let x := (h * ρ ^ 2, a * ρ ^ (m.p - 1))
  have hg : Good m x := good hx.2
  have e : y m x (factor m x) = (h * R ^ 2, a * R ^ (m.p - 1)) := by
    have hR : R = ρ * factor m x := rfl
    rw [y, hR, mul_pow, mul_rpow hx.1.le hg.bound.1.le, ← mul_assoc, ← mul_assoc]
  unfold Wedge.armOut
  have e₁ : (y m x (factor m x)).1 = h * R ^ 2 := congrArg Prod.fst e
  have e₂ : (y m x (factor m x)).2 = a * R ^ (m.p - 1) := congrArg Prod.snd e
  rw [← e₁, ← e₂]
  refine ⟨hg.small, hit (ejectionSpec.valid hg.small) (ejectionSpec.interior hg.small)
    hx.1 hg.bound.1 ((ejectionSpec.q_eq hg.small).trans e₁) ?_ ?_ hg.equation hg.outward⟩
  · rw [ejectionSpec.theta_eq hg.small, angle, data, coeff, y, mul_assoc]
    rfl
  · rw [ejectionSpec.w_eq hg.small, speed, data, coeff, y, mul_assoc]
    rfl

lemma eventually_small (hm : m.Pos) (h a) :
    ∀ᶠ x in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝 a), cuts.SmallAt m x.1 h x.2 := by
  have hp : 0 < m.p - 1 := ejectionSpec.growth_pos .near hm
  have hr : Tendsto Prod.fst ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝 a)) (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have ht := ((hr.pow 2).const_mul h).prodMk_nhds (tendsto_snd.mul (hr.rpow_const (.inr hp.le)))
  rw [zero_pow two_ne_zero, zero_rpow hp.ne', mul_zero, mul_zero] at ht
  have hs : cuts.Small m 0 0 := eventually_good hm
  exact (tendsto_fst.eventually self_mem_nhdsWithin).and
    (ht.eventually ((open_small m).mem_nhds hs))

lemma cmass (hx : cuts.SmallAt m ρ h a) :
    ContinuousAt (cuts.rmass m ρ h) a :=
  continuousAt_const.mul
    ((good hx.2).analytic.continuousAt.tendsto.comp
      (continuousAt_const.prodMk (continuousAt_id.mul_const _)))

lemma to_ref {R} (hR : 0 < R) (hs : arms.Small .near m (h * R ^ 2) (a * R ^ (m.p - 1))) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ t : ℝ → ℝ, ∀ᶠ b in 𝓝 a, ContinuousAt t b ∧ 0 < t b ∧
      Pass m h (m.frame.slice .future ρ h (0, cuts.armAt .future m ρ h b))
        (m.toPhys R (m.armOut R h b)) (t b) := by
  filter_upwards [(eventually_small (ejectionSpec.valid hs).pos h a).curry,
    Ioo_mem_nhdsGT (half_pos hR)] with ρ hr hr'
  refine ⟨fun b => m.duration R h b (cuts.rmass m ρ h b), ?_⟩
  have he := (continuousAt_const.prodMk (continuousAt_const.prodMk
    ((continuousAt_id (x := a)).mul_const _))).eventually (ejectionSpec.eventually_small hs)
  filter_upwards [hr, he] with b hx hb
  have hf := (good hx.2).bound
  have hij : cuts.rmass m ρ h b ∈ Ioo 0 R :=
    ⟨mul_pos hx.1 hf.1,
      (mul_lt_mul_of_pos_left hf.2 hx.1).trans ((lt_div_iff₀ zero_lt_two).mp hr'.2)⟩
  have hp := Wedge.between hb hij
  rw [(matching hx).2.2]
  have hc := hp.1.tendsto.comp (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds (cmass hx)))
  exact ⟨hc, hp.2⟩

lemma physical_regular (s) (hx : cuts.SmallAt m ρ h a) :
    AnalyticAt ℝ (cuts.armAt s m ρ h) a ∧ deriv (cuts.armAt s m ρ h) a ≠ 0 := by
  obtain ⟨ha, hd⟩ := (good hx.2).regular s
  have e : cuts.armAt s m ρ h = fun b => arm s m (h * ρ ^ 2, b * ρ ^ (m.p - 1)) := rfl
  rw [e]
  refine ⟨by cd [ha], ?_⟩
  fd [ha]
  have e' (r : ℝ) : ((0, 1 * r) : Pair) = r • (0, 1) := by vector
  rw [e', map_smul]
  exact smul_ne_zero (rpow_pos_of_pos hx.1 _).ne' hd

lemma on_cut (s) (hx : cuts.SmallAt m ρ h a) :
    m.frame.On ρ h 0 (cuts.armAt s m ρ h a) := by
  have hy := (matching hx).2.1
  cases s
  · exact hy
  · have e : cuts.armAt .past m ρ h a = (cuts.armAt .future m ρ h a).rev :=
      point_flip m .future ..
    rw [e, ← neg_zero]
    exact hy.rev

lemma spec : cuts.Spec where
  pos h := (good h).pos
  zero hm := eventually_good hm
  open_small := open_small
  analytic s := fun h => ((good h).regular s).1
  analytic_factor h := (good h).analytic
  factor_bound h := (good h).bound
  center_zero _ := fun _ => rfl
  rev _ := fun _ => point_flip ..
  factor_zero h := (good h).solves.trans (update_zero ..)
  arm_zero _ := fun _ => arm_zero ..
  mode s := fun hm => mode hm s
  eventually_small hm := eventually_small hm
  analyticAt s := fun h => (physical_regular s h).1
  deriv_ne s := fun h => (physical_regular s h).2
  on_cut s := fun h => on_cut s h
  match_small h := (matching h).1
  match_phys h := (matching h).2.2
  to_ref h := to_ref h

end Construction

public theorem armCutSpec : ArmCutSpec :=
  armCutSpec_of_exists ⟨_, Construction.spec⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

/-!
## Log-radial steps near central frames

The radial hop gives a reference continuation. Use analytic continuation
of passages on the planar slices. By local uniqueness, nearby radial hops,
the zero step, reflection (for real frames), and Euler arm transport are
all respected. Dilation allows changing units.

For the elapsed sign we don't need time differentiation. The radial case
has the right sign; zero elapsed time between different cuts is impossible;
use continuity along small perturbations in a ball around radial motion.

We do the step analysis for a varying frame to cover varying masses as
well in the Euler case. Linearization comes from the homographic theorem.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

open Triple Hom Filter Real Set
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox

namespace RadialStep

/-! ### Continuation and choice of branch -/

attribute [local irreducible] PFrame.slice Hop

@[elab_without_expected_type]
lemma continuation {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {m : P → M} {h j : P → ℝ} {B : P → ℝ × W → RPt 2} {p z δ} {x : P → RPt 2}
    (aim : AimAt ω m h j B p z)
    (ha : AnalyticAt ℝ x p)
    (hg : ∀ᶠ q in 𝓝 p, (sys (m q) 2).Good (h q) (x q) ∧ regJ (x q) = j q • north 2)
    (hop : Hop (m p) (h p) (x p) (B p (j p, z)) δ) :
    ∃ f, Local.Branch (fun q =>
      Hop (m q.1) (h q.1) (x q.1) (B q.1 (j q.1, q.2.1)) q.2.2) f p (z, δ) := by
  obtain ⟨T, e, a, hs, hu⟩ := aim.projection hop
  have hb := analyticAt_id.prod ha
  refine ⟨fun q => T (q, x q), e, a.contDiffAt.analyticAt.comp_of_eq hb rfl, ?_⟩
  have hc : ContinuousAt (fun q => (q.1, x q.1)) (p, z, δ) :=
    hb.continuousAt.tendsto.comp continuousAt_fst
  filter_upwards [(hc.prodMk continuousAt_snd).eventually hu, hc.eventually hs,
    continuousAt_fst.eventually hg] with ⟨q, y⟩ hu hs hg
  refine ⟨hu, ?_⟩
  dsimp only
  rintro rfl
  exact hs hg.1 hg.2

/-! ### Frames with a parameter -/

/-- Frame parameter (a mass triple), log-radius step t, scaled energy,
scaled momentum, and point on source cut. -/
abbrev X := Wedge × ℝ × ℝ × ℝ × W
abbrev Y := W × Pair

def X.t (x : X) := x.2.1
def X.h (x : X) := x.2.2.1
def X.j (x : X) := x.2.2.2.1
def X.z (x : X) := x.2.2.2.2

/-- Regularity for the frame cuts needed at the base mass parameter.
In these assumptions only, the radius goes in x.t. -/
structure Varies (o : Wedge → PFrame) (a : Wedge) : Prop where
  good : (o a).Good
  masses : AnalyticAt ℝ (fun b => (o b).m) a
  speed : ContinuousAt (fun b => (o b).b) a
  domain {r : ℝ} : 0 < r → ∀ᶠ x : X in 𝓝 (a, r, 0, 0, 0),
    (o x.1).Good ∧ (o x.1).On x.t x.h x.j x.z
  slice (s) {r : ℝ} : 0 < r →
    AnalyticAt ℝ (fun x : X => (o x.1).slice s x.t x.h (x.j, x.z)) (a, r, 0, 0, 0)

lemma varies_const {o : PFrame} (ho : o.Good) : Varies (fun _ => o) 0 where
  good := ho
  masses := analyticAt_const
  speed := continuousAt_const
  domain hr :=
    (continuousAt_snd.eventually (ho.eventually_on (ho.on_zero hr))).mono
      fun _ h => ⟨ho, h⟩
  slice s := fun hr =>
    (ho.analytic_slice s (ho.on_zero hr)).comp_of_eq (AnalyticAt.ngSnd analyticAt_id) rfl

lemma varies_euler {m : Wedge} (hm : m.Pos) : Varies Wedge.frame m where
  good := frameSpec.frame hm
  masses := analyticAt_id
  speed := by
    refine hm.analyticAt_bStar.continuousAt.congr ?_
    exact Eventually.mono (Wedge.isOpen_pos.mem_nhds hm) fun _ h => (frameSpec.b_eq h).symm
  domain hr :=
    Eventually.mono (Wedge.open_frame_on.mem_nhds ⟨hm, (frameSpec.frame hm).on_zero hr⟩)
      fun _ h => ⟨frameSpec.frame h.1, h.2⟩
  slice s := fun hr => Wedge.analytic_slice hm s ((frameSpec.frame hm).on_zero hr)

/-! ### Step as local branch -/

variable (o : Wedge → PFrame) (s : Side)

def source (x : X) := (o x.1).slice s 1 x.h (x.j, x.z)

def target (x : X) := (o x.1).slice s (exp x.t) x.h

def stepRel (p : X × Y) : Prop :=
  let x := p.1
  Hop (o x.1).m x.h (source o s x) (target o s x (x.j, p.2.1)) p.2.2

def data (x : X) : Y := (o x.1).stepData s x.t x.h x.j x.z

def guess (x : X) : Y := (0, radialFee s (o x.1).b 0 0 1 (exp x.t))

def base (a : Wedge) (t : ℝ) : X := (a, t, 0, 0, 0)

variable {o} {a : Wedge} (v : Varies o a) (t : ℝ)
include v

lemma source_ok :
    AnalyticAt ℝ (source o s) (base a t) ∧
    ∀ᶠ x in 𝓝 (base a t), (o x.1).Good ∧ (o x.1).On 1 x.h x.j x.z := by
  have hc : AnalyticAt ℝ (fun x => (x.1, (1 : ℝ), x.2.2)) (base a t) := by cd
  exact ⟨(v.slice s one_pos).comp_of_eq hc rfl,
    hc.continuousAt.eventually (v.domain one_pos)⟩

lemma target_ok :
    AimAt ω (fun x : X => (o x.1).m) X.h X.j (target o s) (base a t) 0 ∧
    ∀ᶠ p in 𝓝 (base a t, (0 : W)), (o p.1.1).On (exp p.1.t) p.1.h p.1.j p.2 := by
  have hc : AnalyticAt ℝ (fun p : X × W =>
      (p.1.1, exp p.1.t, p.1.h, p.1.j, p.2)) (base a t, 0) := by
    unfold X.t X.h X.j
    cd
  have hd := hc.continuousAt.eventually (v.domain (exp_pos t))
  refine ⟨⟨AnalyticAt.cAt (v.masses.comp_of_eq (AnalyticAt.ngFst analyticAt_id) rfl), ?_, ?_,
    (AnalyticAt.cAt ((v.slice s (exp_pos t)).comp_of_eq hc rfl)),
    hd.mono fun _ h => ⟨_, h.1.sliceAt s h.2⟩⟩, hd.mono fun _ h => h.2⟩
  · exact cAt_snd.snd.fst
  · exact cAt_snd.snd.snd.fst

lemma radial_left : Radial (o a).b 0 0 1 := Radial.zero v.good.b_pos one_pos

lemma radial_right : Radial (o a).b 0 0 (exp t) := Radial.zero v.good.b_pos (exp_pos t)

lemma speed : Tendsto (fun x : X => (o x.1).b) (𝓝 (base a t)) (𝓝 (o a).b) :=
  v.speed.tendsto.comp continuousAt_fst

/-- The step output is an analytic function defining the Hop
relation near the reference. -/
lemma branch :
    Local.Branch (stepRel o s) (data o s) (base a t) (guess o s (base a t)) := by
  obtain ⟨f, hf⟩ : ∃ f, Local.Branch (stepRel o s) f (base a t) (guess o s (base a t)) := by
    obtain ⟨ha, hg⟩ := source_ok s v t
    refine continuation (target_ok s v t).1 ha ?_
      (hgSpec.radial v.good s (radial_left v) (radial_right v t))
    exact hg.mono fun _ h =>
      let h := h.1.sliceAt s h.2
      ⟨h.good, h.regJ_eq⟩
  have hg : ContinuousAt (guess o s) (base a t) := tendsto_const_nhds.prodMk_nhds
    (radialFee_tendsto s (radial_left v) (radial_right v t) (speed v t)
      tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds continuousAt_snd.fst.rexp)
  exact hf.congr (Local.eventually_eq_choice hf.tendsto hg hf.graph
    fun x => @(o x.1).stepData_choice s x.t x.h x.j x.z)

/-- Test any candidate solution tending to the reference. -/
lemma test {ι : Type} {l : Filter ι} {x : ι → X} {y : ι → Y}
    (hx : Tendsto x l (𝓝 (base a t))) (hy : Tendsto y l (𝓝 (guess o s (base a t)))) :
    ∀ᶠ i in l, stepRel o s (x i, y i) → data o s (x i) = y i :=
  ((hx.prodMk_nhds hy).eventually (branch s v t).graph).mono fun _ e => e.mp

structure Ok (o : Wedge → PFrame) (s : Side) (x : X) : Prop where
  good : (o x.1).Good
  analytic : AnalyticAt ℝ (data o s) x
  source : (o x.1).On 1 x.h x.j x.z
  target : (o x.1).On (exp x.t) x.h x.j (data o s x).1
  hop : stepRel o s (x, data o s x)

lemma eventually_ok : ∀ᶠ x in 𝓝 (base a t), Ok o s x := by
  have h := branch s v t
  filter_upwards [(source_ok s v t).2, h.analytic.eventually_analyticAt,
    (tendsto_id.prodMk_nhds h.tendsto.fst_nhds).eventually (target_ok s v t).2, h.solves]
    with x hx ha ht hp
  exact ⟨hx.1, ha, hx.2, ht, hp⟩

/-! ### The radial, zero-step and mirror identities -/

structure Rad (f : PFrame) (s : Side) (t h j : ℝ) : Prop where
  left : Radial f.b h j 1
  right : Radial f.b h j (exp t)
  eq : f.stepData s t h j 0 = (0, radialFee s f.b h j 1 (exp t))

lemma eventually_rad : ∀ᶠ x in 𝓝 (base a t), Rad (o x.1) s x.t x.h x.j := by
  have hb := speed v t
  have hh : Tendsto X.h (𝓝 (base a t)) (𝓝 0) := continuousAt_snd.snd.fst
  have hj : Tendsto X.j (𝓝 (base a t)) (𝓝 0) := continuousAt_snd.snd.snd.fst
  have ht : Tendsto X.t (𝓝 (base a t)) (𝓝 t) := continuousAt_snd.fst
  have ht' := ht.rexp
  have l := radial_left v
  have r := radial_right v t
  have hf := radialFee_tendsto s l r hb hh hj tendsto_const_nhds ht'
  have hx : Tendsto (fun x : X => ((x.1, x.t, x.h, x.j, 0) : X))
      (𝓝 (base a t)) (𝓝 (base a t)) :=
    continuousAt_fst.prodMk_nhds (ht.prodMk_nhds (hh.prodMk_nhds (hj.prodMk_nhds
      tendsto_const_nhds)))
  filter_upwards [eventually_ok s v t, l.eventually hb hh hj tendsto_const_nhds,
    r.eventually hb hh hj ht', test s v t hx (tendsto_const_nhds.prodMk_nhds hf)]
    with x hx hl hr he
  exact ⟨hl, hr, he (hgSpec.radial hx.good s hl hr)⟩

lemma zero :
    ∀ᶠ x in 𝓝 (base a t), x.t = 0 → data o s x = (x.z, 0) := by
  by_cases ht : t = 0
  · subst t
    have hy : Tendsto (fun x => (x.z, (0 : Pair))) (𝓝 (base a 0))
        (𝓝 (guess o s (base a 0))) := by
      rw [guess, base, X.t, exp_zero, radialFee_self]
      exact continuousAt_snd.snd.snd.snd.prodMk_nhds tendsto_const_nhds
    filter_upwards [eventually_ok s v 0, test s v 0 tendsto_id hy] with x hx he ht
    apply he
    rw [id_eq, stepRel, source, target, ht, exp_zero]
    exact Hop.refl (hx.good.sliceAt s hx.source).good hx.good.central.pos
  · have hc : ContinuousAt X.t (base a t) := continuousAt_snd.fst
    exact (hc.eventually_ne ht).mono fun _ hn he => (hn he).elim

/-- Mirror on the output data. -/
def mirror (y : Y) : Y := (y.1.mirror, y.2.1, -y.2.2)

def X.mirror (x : X) : X := (x.1, x.t, x.h, -x.j, x.z.mirror)

lemma reflection :
    ∀ᶠ x in 𝓝 (base a t), (o x.1).IsReal → data o s x.mirror = mirror (data o s x) := by
  have hc : Continuous W.mirror := W.mirrorL.continuous
  have hm : Tendsto X.mirror (𝓝 (base a t)) (𝓝 (base a t)) := by
    have h : Continuous X.mirror :=
      continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk
        (continuous_snd.snd.snd.fst.neg.prodMk (hc.comp continuous_snd.snd.snd.snd))))
    simpa only [X.mirror, X.t, X.h, X.j, X.z, base, neg_zero, W.mirror_zero]
      using h.tendsto (base a t)
  have hy : Continuous mirror := (hc.comp continuous_fst).prodMk
    (continuous_snd.fst.prodMk continuous_snd.snd.neg)
  have e : mirror (guess o s (base a t)) = guess o s (base a t) := by
    refine Prod.ext W.mirror_zero (Prod.ext rfl ?_)
    exact neg_eq_self.mpr (radialFee_yaw s (radial_left v) (radial_right v t))
  have ht := (hy.tendsto _).comp (branch s v t).tendsto
  rw [e] at ht
  filter_upwards [eventually_ok s v t, test s v t hm ht] with x hx he hr
  have h := Hop.meridian hx.hop hx.good.central.pos (.inl rfl)
  unfold source target at h
  rw [← hx.good.slice_mirror s hr hx.source, ← hx.good.slice_mirror s hr hx.target] at h
  exact he h

/-! ### Sign of physical time -/

omit v

lemma time_neg (r : ℝ) : s.time (-r) = -s.time r := by cases s <;> rfl

lemma time_ne {r : ℝ} (hr : r ≠ 0) : s.time r ≠ 0 := by
  cases s
  · exact hr
  · exact neg_ne_zero.mpr hr

lemma time_continuous : Continuous s.time := by
  cases s
  · exact continuous_id
  · exact continuous_neg

lemma positive_rad {f : PFrame} {t h j : ℝ} (hx : Rad f s t h j) (ht : t ≠ 0) :
    0 < t * s.time (f.stepData s t h j 0).2.1 := by
  rw [hx.eq]
  dsimp only
  rcases lt_or_gt_of_ne ht with ht | ht
  · apply mul_pos_of_neg_of_neg ht
    rw [radialFee_symm, Prod.fst_neg, time_neg, neg_lt_zero]
    exact radialFee_pos s hx.right hx.left (exp_lt_one_iff.mpr ht)
  · exact mul_pos ht (radialFee_pos s hx.left hx.right (one_lt_exp_iff.mpr ht))

def X.withZ (x : X) (z : W) : X := (x.1, x.t, x.h, x.j, z)

lemma ok_ne {s} {x : X} (hx : Ok o s x) (ht : x.t ≠ 0) : (data o s x).2.1 ≠ 0 := by
  intro e
  have hr := Hop.refl (hx.good.sliceAt s hx.source).good hx.good.central.pos
  exact ht ((exp_eq_one_iff _).mp
    (hx.good.eq_of_hop hx.target hx.source hx.hop hr e).1)

include v in
lemma positive :
    ∀ᶠ x in 𝓝 (base a t), x.t ≠ 0 → 0 < x.t * s.time (data o s x).2.1 := by
  have hc : Continuous (fun p : X × W => p.1.withZ p.2) :=
    continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk
      (continuous_fst.snd.snd.fst.prodMk
        (continuous_fst.snd.snd.snd.fst.prodMk continuous_snd)))
  have he : ∀ᶠ p in 𝓝 (base a t, (0 : W)), Ok o s (p.1.withZ p.2) :=
    hc.continuousAt.eventually (eventually_ok s v t)
  obtain ⟨U, hU, V, hV, h⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  have hz : ContinuousAt X.z (base a t) := continuousAt_snd.snd.snd.snd
  filter_upwards [hU, hz.eventually (Metric.ball_mem_nhds 0 hr), eventually_rad s v t]
    with x hu hz hrad ht
  have ok (w : W) (hw : w ∈ Metric.ball 0 r) : Ok o s (x.withZ w) :=
    @h (x, w) ⟨hu, hrV hw⟩
  have cont : ContinuousOn (fun w => x.t * s.time (data o s (x.withZ w)).2.1)
      (Metric.ball 0 r) := by
    intro w hw
    have hcw := (hc.comp (continuous_const (y := x) |>.prodMk continuous_id)).continuousAt
      (x := w)
    have hd := (ok w hw).analytic.continuousAt.snd.fst.tendsto.comp hcw
    exact (tendsto_const_nhds.mul (((time_continuous s).tendsto _).comp hd)).mono_left
      nhdsWithin_le_nhds
  refine lt_of_not_ge fun hn => ?_
  obtain ⟨w, hw, he⟩ := (convex_ball ..).isPreconnected.intermediate_value
    (Metric.mem_ball.mpr hz) (Metric.mem_ball_self hr) cont ⟨hn, (positive_rad s hrad ht).le⟩
  exact mul_ne_zero ht (time_ne s (ok_ne (ok w hw) ht)) he

/-! ### Regular steps -/

lemma scale {x} (hx : Ok o s x) {ρ h j} (hp : 0 < ρ)
    (hh : x.h = h * ρ ^ 2) (hj : x.j = j / ρ) :
    let f := o x.1
    let y := data o s x
    f.On ρ h j x.z ∧ f.On (ρ * exp x.t) h j y.1 ∧
    Hop f.m h (f.slice s ρ h (j, x.z)) (f.slice s (ρ * exp x.t) h (j, y.1))
      (ρ ^ 3 * y.2.1, y.2.2) := by
  have he : h = x.h / ρ ^ 2 := by rw [hh, mul_div_cancel_right₀ _ (pow_ne_zero _ hp.ne')]
  have je : j = ρ * x.j := by rw [hj, mul_div_cancel₀ _ hp.ne']
  dsimp only
  rw [he, je]
  have h := hx.source.scale hp
  rw [mul_one] at h
  refine ⟨h, hx.target.scale hp, ?_⟩
  have hm := hx.good.central.pos
  have e := (o x.1).slice_scale hm s 1 x.h x.j x.z hp
  rw [mul_one] at e
  rw [e, PFrame.slice_scale _ hm _ _ _ _ _ hp]
  exact (hop_dilation_iff hm hp).mpr hx.hop

include v in
lemma regular :
    ∀ᶠ x in 𝓝 (base a t),
      (o x.1).StepAt s x.t x.h x.j x.z ∧ AnalyticAt ℝ (data o s) x := by
  filter_upwards [eventually_ok s v t, eventually_rad s v t, positive s v t,
    zero s v t, reflection s v t]
    with x hx hr hp hz hm
  have ha := hx.analytic.comp_of_eq
    (analyticAt_const (v := x.1) |>.prod (analyticAt_id (z := x.2))) rfl
  exact ⟨{
    analytic := AnalyticAt.ngFst ha
    fee_analytic := AnalyticAt.ngSnd ha
    elapsed_pos := fun ht => pos_of_mul_pos_right (hp ht.ne') ht.le
    elapsed_neg := fun ht => neg_of_mul_pos_right (hp ht.ne) ht.le
    source := fun a b c => (scale s hx a b c).1
    target := fun a b c => (scale s hx a b c).2.1
    hop := fun a b c => (scale s hx a b c).2.2
    step_zero := congrArg Prod.fst hr.eq
    fee_zero := congrArg Prod.snd hr.eq
    zero_step := fun ht => congrArg Prod.fst (hz ht)
    zero_fee := fun ht => congrArg Prod.snd (hz ht)
    mirror := fun h => congrArg Prod.fst (hm h)
  }, hx.analytic⟩

end RadialStep

open RadialStep

/-- In the Euler frame we may vary the masses as well. -/
public theorem Wedge.step_regular {m : Wedge} (hm : m.Pos) (s : Side) (t : ℝ) :
    ∀ᶠ x : Wedge × ℝ × ℝ × ℝ × W in 𝓝 (m, t, 0, 0, 0),
      x.1.frame.StepAt s x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 ∧
      AnalyticAt ℝ (fun y : Wedge × ℝ × ℝ × ℝ × W =>
        y.1.frame.step s y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) x :=
  (regular s (varies_euler hm) t).mono fun _ h => ⟨h.1, (AnalyticAt.ngFst h.2)⟩

lemma regular_fixed {f : PFrame} (hf : f.Good) (s t) :
    ∀ᶠ x : ℝ × ℝ × ℝ × W in 𝓝 (t, 0, 0, 0), f.StepAt s x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (regular s (varies_const hf) t)).mono fun _ h => h.1

lemma transition {f : PFrame} (hf : f.Good) (s t) :
    Transition f s s 0 0 1 (exp t) (radialFee s f.b 0 0 1 (exp t))
      (f.step s t 0 0) (f.fee s t 0 0) := by
  have hc : AnalyticAt ℝ (fun z : W => (t, (0 : ℝ), (0 : ℝ), z)) 0 := by cd
  have h := hc.continuousAt.eventually (regular_fixed hf s t)
  have hx := h.self_of_nhds
  refine ⟨hx.step_zero, hx.fee_zero, (hx.analytic.comp_of_eq hc rfl).differentiableAt,
    (hx.fee_analytic.comp_of_eq hc rfl).differentiableAt, ?_⟩
  filter_upwards [h] with z hz
  have hp := hz.hop one_pos (zero_mul _).symm (zero_div _).symm
  rw [one_mul, one_pow, one_mul] at hp
  exact hp

/-! ### Euler arm transport

Compare unit and exp t cuts on the arm at the same physical energy and
amplitude, near parabolic homothetic motion. Start both cuts from a common
description at a larger mass radius, using the wedge arm transport to give
continuous physical times. At parabolic homothetic data we recover
exactly the expected fee, because this orbit has no period.
-/

namespace RadialStep

attribute [local irreducible] PFrame.slice

def oriented (s : Side) (z : RPt 2) : RPt 2 :=
  match s with
  | .future => z
  | .past => revR 2 z

def anchor (m : Wedge) (s : Side) (R h b) :=
  oriented s (m.toPhys R (m.armOut R h b))

variable {m : Wedge} (hm : m.Pos) (s : Side) {R : ℝ}
include hm

lemma orient {h t} {x y : RPt 2} :
    Pass m h (oriented s x) (oriented s y) (s.time t) ↔ Pass m h x y t := by
  cases s
  · rfl
  · exact pass_rev_iff hm

lemma no_period (hR : 0 < R) {t}
    (p : Pass m 0 (anchor m s R 0 0) (anchor m s R 0 0) t) : t = 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, s.time u = t := by
    cases s
    · exact ⟨t, rfl⟩
    · exact ⟨-t, neg_neg t⟩
  have e := Wedge.duration_no_period hm hR ((orient hm s).mp p)
  rw [e]
  cases s; rfl; exact neg_zero

lemma orient_cut {ρ h b} (hx : armCuts.SmallAt m ρ h b) :
    let r := armCuts.rmass m ρ h b
    m.frame.slice s ρ h (0, armCuts.armAt s m ρ h b) =
      oriented s (m.toPhys r (m.armOut r h b)) := by
  dsimp only
  rw [← armCutSpec.match_phys hx]
  cases s
  · rfl
  · have e : armCuts.armAt .past m ρ h b = (armCuts.armAt .future m ρ h b).rev :=
      armCutSpec.rev .future hx.2
    rw [e, oriented, ← (frameSpec.frame hm).slice_rev .future (armCutSpec.on_cut .future hx),
      neg_zero]
    rfl

abbrev Args := ℝ × ℝ × ℝ

/-- Arm data at cut `r`, arguments (step, energy, amplitude). -/
def atCut (m : Wedge) (s : Side) (r : Args → ℝ) (x : Args) : W :=
  armCuts.armAt s m (r x) x.2.1 x.2.2

lemma to_anchor (t) {r : Args → ℝ} (hr : ContinuousAt r (t, 0, 0))
    (hb : r (t, 0, 0) ∈ Ioo 0 R) :
    atCut m s r (t, 0, 0) = 0 ∧
    Tendsto (atCut m s r) (𝓝 (t, 0, 0)) (𝓝 0) ∧
    ∃ τ : Args → ℝ, ContinuousAt τ (t, 0, 0) ∧
    ∀ᶠ x in 𝓝 (t, 0, 0),
      Pass m x.2.1 (m.frame.slice s (r x) x.2.1 (0, atCut m s r x))
        (anchor m s R x.2.1 x.2.2) (τ x) := by
  have hz := armCutSpec.zero hm
  have h1 : Tendsto (fun x : Args => x.2.1) (𝓝 (t, 0, 0)) (𝓝 0) := continuousAt_snd.fst
  have h2 : Tendsto (fun x : Args => x.2.2) (𝓝 (t, 0, 0)) (𝓝 0) := continuousAt_snd.snd
  have hu := (h1.mul (hr.tendsto.pow 2)).prodMk_nhds
    (h2.mul (hr.tendsto.rpow_const (p := m.p - 1) (.inl hb.1.ne')))
  rw [zero_mul, zero_mul] at hu
  have ha := (armCutSpec.analytic s hz).continuousAt.tendsto.comp hu
  have hf := hr.tendsto.mul ((armCutSpec.analytic_factor hz).continuousAt.tendsto.comp hu)
  rw [armCutSpec.arm_zero s hz] at ha
  rw [armCutSpec.factor_zero hz, mul_one] at hf
  let f := fun x : Args => armCuts.rmass m (r x) x.2.1 x.2.2
  change Tendsto f _ _ at hf
  have hd := Wedge.between (h := 0) (a := 0) (m := m)
    (by rw [zero_mul, zero_mul]; exact ejectionSpec.zero .near hm) hb
  have hd' := hd.1.tendsto.comp (h1.prodMk_nhds (h2.prodMk_nhds hf))
  have ef : f (t, 0, 0) = r (t, 0, 0) := by
    unfold f ArmCuts.rmass
    rw [zero_mul, zero_mul, armCutSpec.factor_zero hz, mul_one]
  refine ⟨?_, ha, fun x => s.time (m.duration R x.2.1 x.2.2 (f x)), ?_, ?_⟩
  · rw [atCut, ArmCuts.armAt, zero_mul, zero_mul, armCutSpec.arm_zero s hz]
  · dsimp only [ContinuousAt]
    rw [ef]
    exact ((time_continuous s).tendsto _).comp hd'
  · have he := (h1.mul_const (R ^ 2)).prodMk_nhds (h2.mul_const (R ^ (m.p - 1)))
    rw [zero_mul, zero_mul] at he
    filter_upwards [(tendsto_const_nhds.prodMk_nhds he).eventually
        (ejectionSpec.eventually_small (ejectionSpec.zero .near hm)),
      hf.eventually (Ioo_mem_nhds hb.1 hb.2),
      hu.eventually ((armCutSpec.open_small m).mem_nhds hz), hr.eventually (lt_mem_nhds hb.1)]
      with x he hf hu hr
    rw [atCut, orient_cut hm s ⟨hr, hu⟩]
    exact (orient hm s).mpr (Wedge.between he hf).2.2

lemma reference (t) (hR : 0 < R) {u v}
    (hp : Pass m 0 (m.frame.slice s 1 0 (0, 0)) (anchor m s R 0 0) u)
    (hq : Pass m 0 (m.frame.slice s (exp t) 0 (0, 0)) (anchor m s R 0 0) v) :
    radialFee s m.frame.b 0 0 1 (exp t) = (u + -v, 0) := by
  have hg := varies_euler hm
  have hh := hgSpec.radial hg.good s (radial_left hg) (radial_right hg t)
  have hz := radialFee_yaw s (radial_left hg) (radial_right hg t)
  refine Prod.ext ?_ hz
  rw [← Prod.mk.eta (p := radialFee ..), hz] at hh
  have e := no_period hm s hR (hp.symm.trans ((hop_zero_iff.mp hh).trans hq hm) hm)
  exact eq_sub_of_add_eq (neg_add_eq_zero.mp e).symm

lemma transport (t) :
    ∀ᶠ x in 𝓝 (t, 0, 0),
      m.frame.step s x.1 x.2.1 0 (atCut m s (fun _ => 1) x) =
        atCut m s (fun x => exp x.1) x := by
  obtain ⟨R, hR, hR'⟩ := exists_gt (max 1 (exp t)) |>.imp fun _ => max_lt_iff.mp
  obtain ⟨e, h, u, hu, hp⟩ := to_anchor hm s t continuousAt_const ⟨one_pos, hR⟩
  obtain ⟨e', h', v, hv, hq⟩ := to_anchor hm s t continuousAt_fst.rexp ⟨exp_pos _, hR'⟩
  have hx := hp.self_of_nhds
  have hy := hq.self_of_nhds
  rw [e] at hx
  rw [e'] at hy
  have ha : Tendsto (fun x => ((m, x.1, x.2.1, 0, atCut m s (fun _ => 1) x) : X))
      (𝓝 (t, 0, 0)) (𝓝 (base m t)) :=
    tendsto_const_nhds.prodMk_nhds (continuousAt_fst.prodMk_nhds
      (continuousAt_snd.fst.prodMk_nhds (tendsto_const_nhds.prodMk_nhds h)))
  have hb : Tendsto (fun x => ((atCut m s (fun x => exp x.1) x, u x + -v x, 0) : Y))
      (𝓝 (t, 0, 0)) (𝓝 (guess Wedge.frame s (base m t))) := by
    rw [guess, base, X.t, reference hm s t (one_pos.trans hR) hx hy]
    exact h'.prodMk_nhds ((hu.add hv.neg).prodMk_nhds tendsto_const_nhds)
  filter_upwards [hp, hq, test s (varies_euler hm) t ha hb] with x hp hq he
  exact congrArg Prod.fst (he (hp.trans hq.symm hm).hop)

end RadialStep

public theorem radialSpec : RadialSpec where
  regular := regular_fixed
  linear hf s t := hgSpec.linear hf one_pos (one_mul _).symm (transition hf s t)
  step_arm {m} hm s t := by
    filter_upwards [transport hm s t] with x hx
    dsimp only
    unfold atCut ArmCuts.armAt at hx
    rw [one_pow, mul_one, one_rpow, mul_one] at hx
    rw [hx, two_mul, exp_add, sq, mul_comm (m.p - 1), exp_mul]

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
