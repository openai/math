module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.ChartSpec
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Flow
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Minimum
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Ratio
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# Positive delay and other results of V.1–4

Here we combine the incoming clock, transformations of the ODEs, and
finite checks. For the exceptional mass locus see Locus.
-/

/-!
## The incoming scalar arc from the unfolded angle

Given the collinear itinerary for each branch, pass to v and clock
as functions on the interval of angle travel (`IsArc`). Includes
the clock initialization at infinity of V.1.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Arc

open Set Filter
open scoped Topology

/-! ## Unfolding the angle -/

structure Path (m : Wedge) (D : Wall) where
  valid : m.Valid (m.post D)
  pass : PassageSpec
  a : ℝ
  b : ℝ
  c : ℝ
  itin : m.Itinerary D a b c

variable {m : Wedge} {D : Wall} (p : Path m D)

def firstWall (m : Wedge) : Wall → ℝ
  | .A => m.alpha
  | .B => 0

local notation "J" => Ioc (start m D) (finish m D)
local notation "α" => m.alpha
local notation "z" => m.post D
local notation "Z" => m.flow z
local notation "R" => m.R z
local notation "T" => m.T z
local notation "β" => firstWall m D

namespace Path

/-- Angle ℓ as a function of flow time: fold back and forth at contacts. -/
def ell (t : ℝ) : ℝ :=
  if t ≤ p.a then β - m.ang D (Z t).theta
  else if t ≤ p.c then β + m.ang D (Z t).theta
  else (β + 2 * α) - m.ang D (Z t).theta

theorem ac : p.a < p.c := lt_trans p.itin.ab p.itin.bc

include p in
theorem pos : m.Pos := p.valid.pos

theorem continuous : Continuous p.ell := by
  have g : Continuous (fun t => m.ang D (Z t).theta) :=
    (continuous_iff_continuousAt.mpr fun x => (m.hasDerivAt_ang D x).continuousAt).comp
      (State.continuous_theta.comp p.valid.continuous_flow)
  refine Continuous.if_le (continuous_const.sub g) ?_ continuous_id' continuous_const ?_
  · refine Continuous.if_le (continuous_const.add g) (continuous_const.sub g)
      continuous_id' continuous_const ?_
    rintro _ rfl
    have hc : m.ang D.other (Z p.c).theta = 0 := p.itin.contact_c
    rw [m.ang_other] at hc
    rw [← sub_eq_zero.mp hc]
    ring
  · rintro _ rfl
    have ha : m.ang D (Z p.a).theta = 0 := p.itin.contact_a
    rw [ite_eq_left p.ac.le, ha, sub_zero, add_zero]

theorem projects (t : ℝ) : Projects m (p.ell t) (Z t).theta := by
  cases D <;> unfold ell <;> split_ifs
  · exact Or.inr (.inl rfl)
  · exact Or.inr (.inr (.inl rfl))
  · right; right; right; simp only [firstWall, Wedge.ang_A]; ring
  · left; exact zero_sub _
  · right; left; exact zero_add _
  · right; right; left; simp only [firstWall, Wedge.ang_B]; ring

theorem beta_sub : β - m.theta D = start m D := by
  cases D
  · rw [start, Wall.sgn_A, one_mul]
    rfl
  · rw [start, Wall.sgn_B, neg_one_mul]
    exact zero_sub _

theorem ell_zero : p.ell 0 = finish m D := by
  rw [ell, ite_eq_right (p.ac.trans p.itin.c0).not_ge, ite_eq_right p.itin.c0.not_ge, Wedge.flow_zero]
  change β + 2 * α - m.theta D = _
  rw [finish, ← beta_sub]; ring

theorem ell_mid : p.ell p.b = mid m D := by
  rw [ell, ite_eq_right p.itin.ab.not_ge, ite_eq_left p.itin.bc.le, p.itin.cross_b]
  change β + m.theta D = _
  cases D
  · change α + m.theta .A = 2 * α - (α - m.theta .A)
    ring
  · exact zero_add _

include p in
theorem limit_Z : Tendsto Z atBot (𝓝 (m.euler (-1))) :=
  p.pass.fromMinus p.pos D

theorem ell_limit : Tendsto p.ell atBot (𝓝 (start m D)) := by
  rw [← beta_sub]
  have th : Tendsto (fun t => (Z t).theta) atBot (𝓝 (m.theta .A)) :=
    (State.continuous_theta.tendsto _).comp p.limit_Z
  refine (tendsto_const_nhds.sub ((m.hasDerivAt_ang D _).continuousAt.tendsto.comp th)).congr' ?_
  exact (eventually_le_atBot p.a).mono fun t ht => by rw [ell, ite_eq_left ht]; rfl

variable {t : ℝ}

def Moving (t : ℝ) : Prop :=
  m.Interior (Z t) ∧ 0 < |m.w (Z t)| ∧
    HasDerivAt p.ell (m.rate (Z t) * |m.w (Z t)|) t

include p in
theorem hasDeriv_ang (hi : m.Interior (Z t)) :
    HasDerivAt (fun x => m.ang D (Z x).theta) (m.rate (Z t) * (D.sgn * m.w (Z t))) t := by
  rw [mul_left_comm]
  exact (m.hasDerivAt_ang D _).comp t (p.valid.hasDerivAt_theta_of_interior hi)

private theorem abs_sign (w : ℝ) : |D.sgn * w| = |w| := by cases D <;> simp

private theorem moving_minus (hi : m.Interior (Z t)) (hv : D.sgn * (Z t).n < 0)
    (C : ℝ) (he : p.ell =ᶠ[𝓝 t] fun x => C - m.ang D (Z x).theta) : p.Moving t := by
  have h : D.sgn * m.w (Z t) < 0 := by
    rw [Wedge.w, ← mul_div_assoc]
    exact div_neg_of_neg_of_pos hv (p.pos.reg_pos hi)
  rw [Moving, ← abs_sign (D := D), abs_of_neg h, mul_neg]
  exact ⟨hi, neg_pos.mpr h, ((p.hasDeriv_ang hi).const_sub C).congr_of_eventuallyEq he⟩

private theorem moving_plus (hi : m.Interior (Z t)) (hv : 0 < D.sgn * (Z t).n)
    (he : p.ell =ᶠ[𝓝 t] fun x => β + m.ang D (Z x).theta) : p.Moving t := by
  have h : 0 < D.sgn * m.w (Z t) := by
    rw [Wedge.w, ← mul_div_assoc]
    exact div_pos hv (p.pos.reg_pos hi)
  rw [Moving, ← abs_sign (D := D), abs_of_pos h]
  exact ⟨hi, h, ((p.hasDeriv_ang hi).const_add _).congr_of_eventuallyEq he⟩

theorem moving_one (h : t < p.a) : p.Moving t := by
  have i := p.itin.in_a t h
  refine p.moving_minus i.interior i.heading β ?_
  exact (gt_mem_nhds h).mono fun s hs => by rw [ell, ite_eq_left hs.le]

theorem moving_two (h : t ∈ Ioo p.a p.c) : p.Moving t := by
  have hi : m.Interior (Z t) ∧ 0 < D.sgn * (Z t).n := by
    rcases lt_trichotomy t p.b with h' | rfl | h'
    · have i := p.itin.out_a t ⟨h.1, h'⟩
      have hd := i.heading
      rw [State.n_rev, mul_neg, neg_lt_zero] at hd
      exact ⟨i.interior, hd⟩
    · rw [p.itin.cross_b]
      have θ := p.pos.theta_mem .A
      refine ⟨θ, ?_⟩
      rw [Wedge.cross, State.n_mk, Wall.sgn_other, neg_neg,
        ← mul_assoc, ← sq, D.sgn_sq, one_mul]
      have h0 := abs_lt.mpr (p.pass.first_mem p.pos D)
      exact mul_pos (p.pos.reg_pos θ) (Real.sqrt_pos.mpr (sub_pos.mpr
        (by simpa only [sq_abs, one_pow] using pow_lt_pow_left₀ h0 (abs_nonneg _) (by decide : 2 ≠ 0))))
    · have i := p.itin.in_c t ⟨h', h.2⟩
      have hd := i.heading
      rw [Wall.sgn_other, neg_mul, neg_lt_zero] at hd
      exact ⟨i.interior, hd⟩
  refine p.moving_plus hi.1 hi.2 ?_
  exact (eventually_mem_set.mpr (Ioo_mem_nhds h.1 h.2)).mono fun s hs => by
    rw [ell, ite_eq_right hs.1.not_ge, ite_eq_left hs.2.le]

theorem moving_three (h : t ∈ Ioo p.c 0) : p.Moving t := by
  have i := p.itin.out_c t h
  have hd := i.heading
  rw [Wall.sgn_other, State.n_rev, neg_mul_neg] at hd
  refine p.moving_minus i.interior hd (β + 2 * α) ?_
  exact (lt_mem_nhds h.1).mono fun s hs => by rw [ell, ite_eq_right (p.ac.trans hs).not_ge,
    ite_eq_right hs.not_ge]

private theorem strict_split {f : ℝ → ℝ} {a c : ℝ} (h : a ≤ c)
    (h1 : StrictMonoOn f (Iic a)) (h2 : StrictMonoOn f (Icc a c)) :
    StrictMonoOn f (Iic c) := by
  intro x _ y hy hl
  rcases le_or_gt y a with hy' | hy'
  · exact h1 (hl.le.trans hy') hy' hl
  rcases lt_or_ge x a with hx | hx
  · exact lt_trans (h1 hx.le self_mem_Iic hx) (h2 ⟨le_rfl, h⟩ ⟨hy'.le, hy⟩ hy')
  · exact h2 ⟨hx, hl.le.trans hy⟩ ⟨hy'.le, hy⟩ hl

theorem strict : StrictMonoOn p.ell (Iic 0) := by
  have key {s} (hs : Convex ℝ s) (h : ∀ x ∈ interior s, p.Moving x) :
      StrictMonoOn p.ell s := by
    apply strictMonoOn_of_deriv_pos hs p.continuous.continuousOn
    intro x hx
    obtain ⟨i, w, d⟩ := h x hx
    rw [d.deriv]; exact mul_pos ((p.valid.flow x).rate_pos i) w
  refine strict_split p.itin.c0.le (strict_split p.ac.le (key (convex_Iic _) ?_)
    (key (convex_Icc _ _) ?_)) (key (convex_Icc _ _) ?_)
  · rw [interior_Iic]; exact fun _ => p.moving_one
  · rw [interior_Icc]; exact fun _ => p.moving_two
  · rw [interior_Icc]; exact fun _ => p.moving_three

theorem moving (h : t < 0) (hi : m.Interior (Z t)) : p.Moving t := by
  rcases lt_trichotomy t p.a with ha | rfl | ha
  · exact p.moving_one ha
  · exact False.elim (p.itin.contact_a.not_interior hi)
  rcases lt_trichotomy t p.c with hc | rfl | hc
  · exact p.moving_two ⟨ha, hc⟩
  · exact False.elim (p.itin.contact_c.not_interior hi)
  · exact p.moving_three ⟨hc, h⟩

theorem mem (h : t ≤ 0) : p.ell t ∈ Ioc (start m D) (finish m D) := by
  rw [← p.ell_zero]
  refine ⟨?_, p.strict.monotoneOn h self_mem_Iic h⟩
  obtain ⟨s, hs⟩ := exists_lt t
  refine lt_of_le_of_lt ?_ (p.strict (hs.le.trans h) h hs)
  exact le_of_tendsto p.ell_limit ((eventually_le_atBot s).mono fun x hx =>
    p.strict.monotoneOn (hx.trans (hs.le.trans h)) (hs.le.trans h) hx)

include p in
theorem span : start m D < finish m D := by
  have a := (p.mem (le_rfl : (0:ℝ) ≤ 0)).1
  rwa [p.ell_zero] at a

variable {x : ℝ}

def time : ℝ → ℝ := Function.invFunOn p.ell (Iic 0)

theorem inv (h : x ∈ J) : p.time x ≤ 0 ∧ p.ell (p.time x) = x := by
  refine Function.invFunOn_pos (s := Iic 0) (f := p.ell) (b := x) ?_
  obtain ⟨t, ht, hx⟩ := ((eventually_le_atBot 0).and (p.ell_limit.eventually (gt_mem_nhds h.1))).exists
  have h0 : x ≤ p.ell 0 := (p.ell_zero).symm ▸ h.2
  obtain ⟨s, hs, eq⟩ := intermediate_value_Icc ht p.continuous.continuousOn ⟨hx.le, h0⟩
  exact ⟨s, hs.2, eq⟩

theorem time_ell (h : t ≤ 0) : p.time (p.ell t) = t := by
  obtain ⟨l, e⟩ := p.inv (p.mem h)
  exact p.strict.injOn l h e

theorem time_lt (h : x ∈ J) (ht : t ≤ 0) : p.time x < t ↔ x < p.ell t := by
  rw [← p.strict.lt_iff_lt (p.inv h).1 ht, (p.inv h).2]

theorem time_c : ContinuousOn p.time J := by
  intro x hx
  apply tendsto_order.mpr
  obtain ⟨h, e⟩ := p.inv hx
  constructor
  · intro t ht
    have u := ht.le.trans h
    have l := p.strict u h ht
    rw [e] at l
    filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds l).filter_mono nhdsWithin_le_nhds] with y hy yl
    rw [← p.strict.lt_iff_lt u (p.inv hy).1, (p.inv hy).2]
    exact yl
  · intro t ht
    rcases le_or_gt t 0 with a|a
    · have l := (p.time_lt hx a).mp ht
      filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds l).filter_mono nhdsWithin_le_nhds] with y hy yl
      exact (p.time_lt hy a).mpr yl
    · exact (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun y hy =>
        (p.inv hy).1.trans_lt a

theorem time_limit : Tendsto p.time (𝓝[>] (start m D)) atBot := by
  apply tendsto_atBot.mpr
  intro t
  have h := min_le_right t 0
  filter_upwards [Ioc_mem_nhdsGT p.span,
    (gt_mem_nhds (p.mem h).1).filter_mono nhdsWithin_le_nhds] with y hy yl
  exact ((p.time_lt hy h).mpr yl).le.trans (min_le_left _ _)

end Path

/-! ## Initializing the clock at minus infinity

The incoming angle increment g tends to zero, and by the local
separatrix asymptotics
  w/g → p/2,     R³ g → 0.
Here w is absolute angular velocity in McGehee time. Therefore

  (v + 1)/g² → p/8

by l'Hôpital. To get the clock asymptotics by the same method, we
use a version with an unknown limit constant (here the delay).
-/

/-- If both differentiable and denominator has nonzero derivative,
the ratio of derivatives tends to a finite limit, and the denominator
function tends to zero, then the numerator function has a finite limit as well. -/
private theorem extend {f g : ℝ → ℝ} {c : ℝ}
    (hd : ∀ᶠ t in atBot, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ g t ∧ deriv g t ≠ 0)
    (hg : Tendsto g atBot (𝓝 0))
    (h : Tendsto (fun t => deriv f t / deriv g t) atBot (𝓝 c)) :
    ∃ d, Tendsto f atBot (𝓝 d) := by
  obtain ⟨C, hC⟩ := exists_gt |c|
  obtain ⟨b, hb⟩ := eventually_atBot.mp (hd.and (h.abs.eventually (gt_mem_nhds hC)))
  have key (x y : ℝ) (hy : y ≤ b) (hxy : x ≤ y) : |f y - f x| ≤ |g y - g x| * C := by
    rcases hxy.eq_or_lt with rfl|hl
    · simp
    obtain ⟨t, ht, e⟩ := exists_ratio_deriv_eq_ratio_slope f hl
      (fun _ u => (hb _ (u.2.trans hy)).1.1.continuousAt.continuousWithinAt)
      (fun _ u => (hb _ (u.2.le.trans hy)).1.1.differentiableWithinAt) g
      (fun _ u => (hb _ (u.2.trans hy)).1.2.1.continuousAt.continuousWithinAt)
      (fun _ u => (hb _ (u.2.le.trans hy)).1.2.1.differentiableWithinAt)
    obtain ⟨⟨_, _, ne⟩, l⟩ := hb t (ht.2.le.trans hy)
    rw [← (div_eq_iff ne).mpr e, mul_div_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_left l.le (abs_nonneg _)
  rw [← cauchy_map_iff_exists_tendsto, IsUniformAddGroup.cauchy_map_iff_tendsto]
  refine ⟨inferInstance, squeeze_zero_norm' (a := fun p => |g p.1 - g p.2| * C) ?_ ?_⟩
  · filter_upwards [tendsto_fst.eventually (eventually_le_atBot b),
      tendsto_snd.eventually (eventually_le_atBot b)] with p hx hy
    rw [Real.norm_eq_abs]
    rcases le_total p.2 p.1 with l|l
    · exact key _ _ hx l
    · rw [abs_sub_comm, abs_sub_comm (g _)]
      exact key _ _ hy l
  · have l := ((hg.comp tendsto_fst).sub (hg.comp tendsto_snd)).abs.mul_const C
    rwa [sub_self, abs_zero, zero_mul] at l

private theorem extend_ratio {f g r : ℝ → ℝ} {c : ℝ}
    (hg : Tendsto g atBot (𝓝 0)) (hr : Tendsto r atBot (𝓝 c))
    (hd : ∀ᶠ t in atBot, ∃ s : ℝ, 0 < s ∧ HasDerivAt g s t ∧ HasDerivAt f (r t * s) t) :
    ∃ d, Tendsto f atBot (𝓝 d) ∧
      Tendsto (fun t => (f t - d) / g t) atBot (𝓝 c) := by
  have hd' : ∀ᶠ t in atBot, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ g t ∧ deriv g t ≠ 0 :=
    hd.mono fun _ ⟨_, hs, d, e⟩ => ⟨e.differentiableAt, d.differentiableAt,
      ne_of_eq_of_ne d.deriv hs.ne'⟩
  have h : Tendsto (fun t => deriv f t / deriv g t) atBot (𝓝 c) :=
    hr.congr' (hd.mono fun _ ⟨_, hs, d, e⟩ => by
      dsimp only
      rw [e.deriv, d.deriv, mul_div_cancel_right₀ _ hs.ne'])
  obtain ⟨d, l⟩ := extend hd' hg h
  refine ⟨d, l, deriv.lhopital_zero_atBot (hd'.mono fun _ h => h.1.sub_const d)
    (hd'.mono fun _ h => h.2.2) (sub_self d ▸ l.sub_const d) hg ?_⟩
  exact h.congr fun t => by rw [deriv_sub_const]

namespace Path

def gap (t : ℝ) := p.ell t - start m D

local notation "g" => p.gap
local notation "v" => (fun t => State.v (Z t))
local notation "w" => (fun t => |m.w (Z t)|)
local notation "rate" => (fun t => m.rate (Z t))

theorem g_lim : Tendsto g atBot (𝓝 0) := sub_self (start m D) ▸ p.ell_limit.sub_const _

theorem g_pos : ∀ᶠ t in atBot, 0 < g t :=
  (eventually_le_atBot 0).mono fun _ h => sub_pos.mpr (p.mem h).1

theorem g_eq {t} (h : t ≤ p.a) :
    g t = D.sgn * (m.theta .A - (Z t).theta) := by
  rw [gap, ell, ite_eq_left h, ← beta_sub]
  cases D
  · rw [Wedge.ang_A, Wall.sgn_A]; ring
  · rw [Wedge.ang_B, Wall.sgn_B, ← m.ang_theta .B, Wedge.ang_B]; ring

include p in
theorem v_lim : Tendsto (v) atBot (𝓝 (-1)) :=
  (State.continuous_v.tendsto _).comp p.limit_Z

-- Equations on the first leg.
theorem diff : ∀ᶠ t in atBot, 0 < rate t ∧ 0 < w t ∧
    HasDerivAt g (rate t * w t) t ∧ HasDerivAt (v) (rate t * w t^2 / 2) t := by
  filter_upwards [eventually_lt_atBot p.a] with t ht
  obtain ⟨hi, hw, hd⟩ := p.moving_one ht
  have dv := p.valid.hasDerivAt_v_of_interior hi
  rw [p.valid.q_flow_zero rfl t, zero_div, add_zero] at dv
  rw [sq_abs]
  exact ⟨(p.valid.flow t).rate_pos hi, hw, hd.sub_const _, dv⟩

-- Angular asymptotics on the arm from E-.
theorem angle_limit (ej : EjectionSpec) :
    Tendsto (fun t => w t / g t) atBot (𝓝 (m.p/2)) ∧
    Tendsto (fun t => R t ^ 3 * g t) atBot (𝓝 0) := by
  have hR := p.pass.R_limit p.pos D
  have gt := ej.p_gt p.pos
  obtain ⟨C, _, arm⟩ := p.pass.arm p.pos D
  let B := fun t => C * R t ^ (-m.p)
  let F := fun t => arms.coeff .far m 0 (B t)
  have hB : Tendsto B atBot (𝓝 0) :=
    mul_zero C ▸ (((tendsto_rpow_neg_atTop
      (lt_trans (by norm_num : (0:ℝ) < 3) gt)).comp hR).const_mul C)
  have hBR : Tendsto (fun t => R t ^ 3 * B t) atBot (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr gt)).comp hR).const_mul C
    rw [mul_zero] at h
    refine h.congr fun t => ?_
    dsimp only [Function.comp_apply, B]
    rw [neg_sub, sub_eq_add_neg, Real.rpow_add (m.R_pos _ _), Real.rpow_ofNat]
    ring
  have hF : Tendsto F atBot (𝓝 (1, m.p/2)) := by
    rw [← ArmSide.growth_far, ← ej.coeff_zero _ p.pos]
    exact (ej.analytic_coeff (ej.zero _ p.pos)).continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hB))
  have hform : ∀ᶠ t in atBot, g t = D.sgn * B t * (F t).1 ∧ w t = |B t * (F t).2| := by
    filter_upwards [arm, eventually_le_atBot p.a] with t ht hl
    rw [p.g_eq hl, ht.2, ej.theta_eq ht.1, ej.w_eq ht.1, abs_neg,
      sub_sub_cancel, ← mul_assoc]
    exact ⟨rfl, rfl⟩
  rw [nhds_prod_eq] at hF
  have p2 : 0 < m.p/2 := half_pos (lt_trans (by norm_num) gt)
  constructor
  · have f₁ : Tendsto (fun t => (F t).1) atBot (𝓝 1) := hF.fst
    have f₂ : Tendsto (fun t => (F t).2) atBot (𝓝 (m.p/2)) := hF.snd
    have l := (f₂.div f₁ one_ne_zero).abs
    rw [div_one, abs_of_pos p2] at l
    refine l.congr' ?_
    filter_upwards [hform, p.g_pos] with t ht hg
    have nb : B t ≠ 0 := by
      intro h0
      rw [ht.1, h0, mul_zero, zero_mul] at hg
      exact (lt_irrefl _ hg)
    rw [ht.2, ← abs_of_pos hg, ht.1, mul_assoc D.sgn, abs_sign,
      ← abs_div, mul_div_mul_left _ _ nb]
    rfl
  · have l := (hBR.const_mul D.sgn).mul hF.fst
    rw [mul_zero, zero_mul] at l
    refine l.congr' ?_
    filter_upwards [hform] with t ht
    rw [ht.1]
    ring

theorem gap_sq_lim : Tendsto (fun t => g t ^ 2) atBot (𝓝 0) := by
  simpa only [zero_pow (by decide : 2 ≠ 0)] using p.g_lim.pow 2

theorem Rg_lim (ej : EjectionSpec) : Tendsto (fun t => R t ^ 3 * g t ^ 2) atBot (𝓝 0) := by
  have h := (p.angle_limit ej).2.mul p.g_lim
  rw [mul_zero] at h
  exact h.congr fun _ => (mul_assoc ..).trans (congrArg _ (sq _).symm)

theorem velocity_limit (ej : EjectionSpec) :
    Tendsto (fun t => (v t + 1) / g t ^ 2) atBot (𝓝 (m.p/8)) := by
  have h := (p.angle_limit ej).1.div_const 4
  rw [show m.p/2/4 = m.p/8 by ring] at h
  obtain ⟨d, l, e⟩ := extend_ratio (f := v) p.gap_sq_lim h (by
    filter_upwards [p.g_pos, p.diff] with t hg hd
    obtain ⟨hr, hw, dg, dv⟩ := hd
    refine ⟨_, ?_, dg.pow 2, ?_⟩
    · simpa using mul_pos (mul_pos zero_lt_two hg) (mul_pos hr hw)
    · refine dv.congr_deriv ?_
      norm_num only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
      field_simp
      ring
  )
  rw [tendsto_nhds_unique l p.v_lim] at e
  simpa only [sub_neg_eq_add] using e

-- For convenience work with physical times multiplied by 3 bStar / 2.
def mult (m : Wedge) := 3/2 * m.bStar

def excess (m : Wedge) (D : Wall) (t : ℝ) := -(mult m * m.T (m.post D) t) - m.R (m.post D) t ^ 3

def clock (m : Wedge) (D : Wall) (d t : ℝ) :=
  mult m * (m.T (m.post D) t + d) / m.R (m.post D) t ^ 3

include p

theorem mult_pos : 0 < mult m := mul_pos (by norm_num) p.pos.bStar_pos

theorem cube_deriv (t : ℝ) :
    HasDerivAt (fun x => R x ^ 3) (3/2 * v t * (rate t * R t ^ 3)) t :=
  ((p.valid.hasDerivAt_R t).pow 3).congr_deriv (by
    simp only [Nat.reduceSub, Nat.cast_ofNat]; ring)

theorem scaled_deriv (t : ℝ) :
    HasDerivAt (fun x => mult m * T x) (3/2 * (rate t * R t ^ 3)) t :=
  ((p.valid.hasDerivAt_T t).const_mul (mult m)).congr_deriv (by
    rw [mult, mul_assoc, mul_div_cancel₀ _ p.pos.bStar_pos.ne'])

theorem excess_deriv (t : ℝ) :
    HasDerivAt (excess m D) (-(3/2) * (v t + 1) * (rate t * R t ^ 3)) t :=
  ((p.scaled_deriv t).neg.sub (p.cube_deriv t)).congr_deriv (by ring)

theorem clock_deriv (d t : ℝ) :
    HasDerivAt (clock m D d) (rate t * (3/2) * (1 - v t * clock m D d t)) t := by
  have hr : R t ^ 3 ≠ 0 := pow_ne_zero _ (m.R_pos _ _).ne'
  have dh : HasDerivAt (fun x => mult m * (T x + d)) (3/2 * (rate t * R t ^ 3)) t := by
    simp only [mul_add]
    exact (p.scaled_deriv t).add_const _
  refine (dh.div (p.cube_deriv t) hr).congr_deriv ?_
  dsimp only [clock]
  generalize mult m * _ = n
  generalize R t ^ 3 = r at hr ⊢
  field_simp

/-- Use l'Hôpital again. Divide excess time (minus a suitable constant)
by R³ g² and we will get the negative clock coefficient; the logarithmic
derivative k of R³ g² in McGehee time tends to p − 3/2 > 0. -/
theorem clock_limit (ej : EjectionSpec) :
    ∃ d, m.InDelay z d ∧ Tendsto (fun t => (clock m D d t + 1) / g t ^ 2)
      atBot (𝓝 ((3/2) * (m.p/8) / (m.p - 3/2))) := by
  let k := fun t => (3/2) * v t + 2 * (w t / g t)
  have lk : Tendsto k atBot (𝓝 (m.p - 3/2)) := by
    rw [show m.p - 3/2 = (3/2)*(-1) + 2*(m.p/2) by ring]
    exact (p.v_lim.const_mul _).add ((p.angle_limit ej).1.const_mul _)
  have kp : 0 < m.p - 3/2 :=
    sub_pos.mpr (lt_trans (by norm_num : (3:ℝ)/2 < 3) (ej.p_gt p.pos))
  have ratio := ((p.velocity_limit ej).const_mul (-(3/2))).div lk kp.ne'
  obtain ⟨e, l, r⟩ := extend_ratio (f := excess m D) (p.Rg_lim ej) ratio (by
    filter_upwards [p.g_pos, p.diff, lk.eventually (lt_mem_nhds kp)] with t hg hd hk
    obtain ⟨hr, _, dg, _⟩ := hd
    refine ⟨k t * (g t ^ 2 * (rate t * R t ^ 3)), mul_pos hk
      (mul_pos (pow_pos hg _) (mul_pos hr (pow_pos (m.R_pos _ _) _))), ?_, ?_⟩
    · refine ((p.cube_deriv t).mul (dg.pow 2)).congr_deriv ?_
      simp only [Nat.reduceSub, Nat.cast_ofNat, k, pow_one, Pi.pow_apply]
      field_simp
    · refine (p.excess_deriv t).congr_deriv ?_
      dsimp only [Pi.div_apply]
      rw [← mul_assoc (_ / _) (k t), div_mul_cancel₀ _ hk.ne',
        ← mul_assoc _ (_ ^ 2), mul_assoc (-(3/2)) _ (_ ^ 2), div_mul_cancel₀ _ (pow_pos hg 2).ne']
  )
  refine ⟨e / mult m, ?_, ?_⟩
  · refine (l.div_const _).congr fun t => ?_
    rw [excess, sub_div, neg_div, mul_div_cancel_left₀ _ p.mult_pos.ne']
    congr 1
    rw [mult, div_mul_eq_mul_div, div_div_eq_mul_div]
    ring
  · have h := r.neg
    rw [neg_mul, neg_div, neg_neg] at h
    refine h.congr fun t => ?_
    dsimp only [excess, clock]
    have ht := (pow_pos (m.R_pos z t) 3).ne'
    rw [mul_add, mul_div_cancel₀ _ p.mult_pos.ne', div_add_one ht, ← div_div,
      ← neg_div, ← neg_div]
    congr 2
    ring

theorem rates (ej : EjectionSpec) :
    Tendsto (fun t => R t ^ 3 * (v t + 1)) atBot (𝓝 0) ∧
    Tendsto (fun t => R t ^ 3 * m.w (Z t)) atBot (𝓝 0) := by
  constructor
  · have l := (p.Rg_lim ej).mul (p.velocity_limit ej)
    rw [zero_mul] at l
    refine l.congr' ?_
    filter_upwards [p.g_pos] with t hg
    rw [mul_assoc, mul_div_cancel₀ _ (pow_pos hg _).ne']
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have l := (p.angle_limit ej).2.mul (p.angle_limit ej).1
    rw [zero_mul] at l
    refine l.congr' ?_
    filter_upwards [p.g_pos] with t hg
    rw [mul_assoc, mul_div_cancel₀ _ hg.ne', Real.norm_eq_abs, abs_mul,
      abs_of_pos (pow_pos (m.R_pos _ _) _)]

/-! ## The pair as a function of ℓ -/

omit p

private theorem projects_unique {x y ℓ : ℝ} (hx : x ∈ Icc 0 α) (hy : y ∈ Icc 0 α)
    (px : Projects m ℓ x) (py : Projects m ℓ y) : x = y := by
  rw [mem_Icc] at hx hy
  unfold Projects at px py
  grind

include p in
theorem exists_arc (ej : EjectionSpec) :
    ∃ d f, IsArc m D d f := by
  obtain ⟨d, delay, asym⟩ := p.clock_limit ej
  let F := fun t => (v t, clock m D d t)
  have Fc : Continuous F :=
    (State.continuous_v.comp p.valid.continuous_flow).prodMk
      (continuous_iff_continuousAt.mpr fun t => (p.clock_deriv d t).continuousAt)
  let f := fun x => if x = start m D then ((-1, -1) : Plane) else F (p.time x)
  have eq {x} (hx : x ∈ J) : f x = F (p.time x) := ite_eq_right hx.1.ne'
  have eq' {t} (ht : t ≤ 0) : f (p.ell t) = F t := by
    rw [eq (p.mem ht), p.time_ell ht]
  have init : f (start m D) = (-1, -1) := ite_eq_left rfl
  have nr : J ∈ 𝓝[>] (start m D) := Ioc_mem_nhdsGT p.span
  refine ⟨d, f, delay, ?_, init, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have cj : ContinuousOn f J := (Fc.comp_continuousOn p.time_c).congr fun _ => eq
    intro x hx
    rcases hx.1.eq_or_lt with hx0 | hx0
    · subst x
      rw [← Ioc_insert_left p.span.le, continuousWithinAt_insert_self]
      unfold ContinuousWithinAt
      rw [init, nhdsWithin_Ioc_eq_nhdsGT p.span]
      have cl : Tendsto (clock m D d) atBot (𝓝 (-1)) := by
        have u := (asym.mul p.gap_sq_lim).sub_const 1
        rw [mul_zero, zero_sub] at u
        refine u.congr' ?_
        filter_upwards [p.g_pos] with t hg
        rw [div_mul_cancel₀ _ (pow_pos hg 2).ne', add_sub_cancel_right]
      exact ((p.v_lim.prodMk_nhds cl).comp p.time_limit).congr'
        ((eventually_mem_set.mpr nr).mono fun x hx => (eq hx).symm)
    · apply (cj x ⟨hx0, hx.2⟩).mono_of_mem_nhdsWithin
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx0), self_mem_nhdsWithin] with y hy hym
      exact ⟨hy, hym.2⟩
  · intro x hx
    rw [eq hx]
    exact p.pass.v_mem p.pos D (p.inv hx).1
  · rw [← p.ell_mid, eq' (p.itin.bc.trans p.itin.c0).le]
    exact congrArg State.v p.itin.cross_b
  · rw [← p.ell_zero, eq' le_rfl]
    simp only [F, clock, Wedge.flow_zero, Wedge.R_zero, Wedge.T_zero, zero_add, one_pow, div_one]
    rfl
  · refine ((p.velocity_limit ej).comp p.time_limit).congr' ?_
    filter_upwards [nr] with x hx
    rw [Function.comp_apply, gap, (p.inv hx).2, eq hx]
  · refine (asym.comp p.time_limit).congr' ?_
    filter_upwards [nr] with x hx
    rw [Function.comp_apply, gap, (p.inv hx).2, eq hx]
  · intro x θ hx hproj hθ
    have hj : x ∈ J := ⟨hx.1, hx.2.le⟩
    let t := p.time x
    have hz := p.valid.flow t
    have hq := p.valid.q_flow_zero rfl t
    have ht : t < 0 := (p.time_lt hj le_rfl).mpr (p.ell_zero.symm ▸ hx.2)
    have projZ := p.projects t
    rw [(p.inv hj).2] at projZ
    have eqθ := projects_unique hz.theta_mem (Ioo_subset_Icc_self hθ) projZ hproj
    subst θ
    obtain ⟨_, hw, de⟩ := p.moving ht hθ
    have hr := hz.rate_pos hθ
    have nh : ∀ᶠ y in 𝓝 x, y ∈ J := eventually_mem_set.mpr (Ioc_mem_nhds hx.1 hx.2)
    have dt := de.of_local_left_inverse
      (p.time_c.continuousAt (eventually_mem_set.mp nh)) (mul_pos hr hw).ne'
      (nh.mono fun _ h => (p.inv h).2)
    rw [eq hj]
    dsimp only [F]
    refine ⟨w t, hw, ?_, ?_, ?_⟩
    · have he := hz.energy hθ
      rw [hq, add_zero] at he
      simpa only [sq_abs] using he
    · have dv := p.valid.hasDerivAt_v_of_interior hθ
      rw [hq, zero_div, add_zero, ← sq_abs] at dv
      refine ((dv.comp x dt).congr_of_eventuallyEq
        (nh.mono fun _ h => congrArg Prod.fst (eq h))).congr_deriv ?_
      dsimp only
      field_simp
    · refine (((p.clock_deriv d t).comp x dt).congr_of_eventuallyEq
        (nh.mono fun _ h => congrArg Prod.snd (eq h))).congr_deriv ?_
      dsimp only
      field_simp
      rfl

end Path

/-- Scalar arc and velocity limit rates on each branch. -/
public theorem incoming (ej : EjectionSpec) (pass : PassageSpec) (hm : m.Pos) :
    (∃ d f, IsArc m D d f) ∧
    Tendsto (fun t => R t ^ 3 * ((Z t).v + 1)) atBot (𝓝 0) ∧
    Tendsto (fun t => R t ^ 3 * m.w (Z t)) atBot (𝓝 0) := by
  obtain ⟨a, b, c, h⟩ := pass.itinerary hm D
  let path : Path m D := ⟨pass.valid hm D, pass, a, b, c, h⟩
  exact ⟨path.exists_arc ej, path.rates ej⟩

private theorem reversal (hs : m.second .A + m.second .B = 0) :
    (m.post D).rev = m.post D.other := by
  have h : m.second D.other = -m.second D := by
    rw [eq_neg_iff_add_eq_zero]
    cases D
    · rwa [Wall.other_A, add_comm]
    · exact hs
  simp only [Wedge.post, Wedge.cross, h, State.rev, State.q_mk, State.theta_mk,
    State.v_mk, State.n_mk, neg_sq, Wall.sgn_other, neg_mul, neg_neg]

private theorem both (pass : PassageSpec) (hm : m.Pos)
    (hs : m.second .A + m.second .B = 0) {d e : ℝ}
    (hd : m.InDelay z d) (he : m.InDelay (m.post D.other) e) : TwoEnds m D (d + e) := by
  have hz := pass.valid hm D
  rw [← reversal hs] at he
  refine ((hd.comp tendsto_fst).add
    (he.comp (tendsto_neg_atTop_atBot.comp tendsto_snd))).congr fun x => ?_
  dsimp only [Function.comp_apply]
  rw [hz.T_rev, hz.R_rev, neg_neg, neg_neg]
  ring

/-- The two-ended limit on a reversed pair of branches. -/
public theorem through (pass : PassageSpec) (hm : m.Pos)
    (hs : m.second .A + m.second .B = 0) {dA dB : ℝ}
    (hA : m.InDelay (m.post .A) dA) (hB : m.InDelay (m.post .B) dB) :
    (m.post D).rev = m.post D.other ∧ TwoEnds m D (dA+dB) := by
  refine ⟨reversal hs, ?_⟩
  cases D
  · exact both pass hm hs hA hB
  · rw [add_comm]; exact both pass hm hs hB hA

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay.Arc

/-!
## Results
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay

open Set
open scoped Real

variable {m : Wedge} {p : Param ℝ}

namespace Realizes

variable (cs : ChartSpec) (hp : Realizes m p)
include hp

/-! ## Translating the angles -/

section
open Real

private theorem cosHalf (D : Wall) : 0 < cos (m.theta D / 2) :=
  cos_pos_of_mem_Ioo (hp.pos.angle_mem
    (by obtain ⟨a, b⟩ := hp.pos.theta_mem D; constructor <;> est [a, b]))

private theorem tanHalf (D : Wall) :
    Param.halfTan (tan (m.theta D)) = tan (m.theta D / 2) := by
  have h := hp.pos.cos_theta_pos D
  have c := cos_two_mul (m.theta D / 2)
  have s := sin_two_mul (m.theta D / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at c s
  rw [Param.halfTan, root_eq, div_eq_iff (add_pos_of_pos_of_nonneg one_pos (sqrt_nonneg _)).ne']
  vector [c, s, tan_mul_cos h.ne', tan_mul_cos (hp.cosHalf D).ne',
    inv_sqrt_one_add_tan_sq h, h]

include cs

private theorem test_nn {u v : ℝ} (hu : 0 < cos u) (hv : 0 < cos v)
    (h : 2 * m.theta .A + (u+v) ∈ Icc (-(π/2)) (π/2)) :
    0 ≤ p.test (tan u) (tan v) := by
  have ha := hp.pos.cos_theta_pos .A
  rw [← mul_nonneg_iff_of_pos_right
    (mul_pos (pow_pos ha 2) (mul_pos hu hv))]
  refine (cos_nonneg_of_mem_Icc h).trans_eq ?_
  rw [Param.test, (cs.angles hp).1, two_mul (m.theta _), cos_add, cos_add, cos_add, sin_add, sin_add]
  vector [tan_mul_cos hu.ne', tan_mul_cos hv.ne', tan_mul_cos ha.ne']

private theorem test4_nn (h : 4 * m.theta .A + m.theta .B ≤ π) :
    0 ≤ p.test4 := by
  rw [Param.test4, (cs.angles hp).2, hp.tanHalf]
  have k := hp.test_nn cs (hp.cosHalf .B) (v := 0) (by simp)
    (by constructor <;> est [h, (hp.pos.theta_mem .A).1, (hp.pos.theta_mem .B).1])
  rwa [tan_zero] at k

private theorem test5_out (h : p.test5 < 0) :
    π < 5 * m.theta .A + 2 * m.theta .B := by
  by_contra! k
  apply h.not_ge
  rw [Param.test5, (cs.angles hp).1, (cs.angles hp).2, hp.tanHalf]
  exact hp.test_nn cs (hp.pos.cos_theta_pos _) (hp.cosHalf _)
    (by constructor <;> est [k, (hp.pos.theta_mem .A).1, (hp.pos.theta_mem .B).1])

end

/-! ## Combining the tours -/

variable {t : Tour p}

private theorem star_test (ht : t.Tracks m) :
    (m.second .A + m.second .B) * p.vDen =
      2 * (1 - p.uF) / (1+p.σ) * (t.aStar - p.a) := by
  rw [← ht.vAB, ← ht.vBA]
  have u : p.uF^2 = 1 - p.α := hp.uF_sq
  simp only [Tour.vAB, Tour.vA, Tour.vBA, Param.lastV, Param.farV, Param.vBase,
    Tour.aStar, Param.aStar, Tour.sum, Param.m, Param.B, Param.A, Param.β]
  vector [hp.vDen_pos, add_pos one_pos hp.σ_pos, u, hp.uF_neg.trans one_pos]

private theorem factor_pos : 0 < 2 * (1 - p.uF) / (1+p.σ) :=
  div_pos (mul_pos zero_lt_two (sub_pos.mpr (hp.uF_neg.trans one_pos))) (add_pos one_pos hp.σ_pos)

include cs

private theorem speed : speedUnit m = p.lambda * p.γ := by
  rw [speedUnit, cs.scale_eq hp]; vector [hp.scale_pos]

private theorem signs (ht : t.Tracks m) :
    (0 < s m ↔ p.a < t.aStar) ∧ (s m < 0 ↔ t.aStar < p.a) := by
  have pos : 0 < speedUnit m := hp.speed cs ▸ mul_pos hp.lambda_pos hp.γ_pos
  rw [← not_le (b := s m), s, mul_pos_iff_of_pos_left pos, mul_nonneg_iff_of_pos_left pos,
    ← mul_pos_iff_of_pos_right hp.vDen_pos, ← mul_nonneg_iff_of_pos_right hp.vDen_pos,
    hp.star_test ht, mul_pos_iff_of_pos_left hp.factor_pos, mul_nonneg_iff_of_pos_left hp.factor_pos,
    sub_pos, sub_nonneg, not_le]
  exact ⟨.rfl, .rfl⟩

private theorem tour (ej : EjectionSpec) (ps : PassageSpec) (hr : p.Ready) :
    ∃ t : Tour p, t.Valid ∧ t.Tracks m ∧
      (m.second .A + m.second .B = 0 →
        ∀ {dA dB}, m.InDelay (m.post .A) dA → m.InDelay (m.post .B) dB →
        scale m * (dA + dB) = p.δ * t.delay) := by
  choose d f hf using fun D => (Arc.incoming (D := D) ej ps hp.pos).1
  obtain ⟨t, hv, ht, a, b⟩ := cs.transform hp hr hf
  refine ⟨t, hv, ht, fun h dA dB ha hb => ?_⟩
  rw [tendsto_nhds_unique ha (hf _).delay, tendsto_nhds_unique hb (hf _).delay]
  rw [← ht.vAB, ← ht.vBA] at h
  rw [Tour.delay, Param.delay]
  rw [cs.scale_eq hp, Param.β, Param.α] at a b
  vector [a, b, h, hp.γ_pos, hp.lambda_pos]

end Realizes

private theorem wedgeParam (hm : m.Ordered) : Realizes m ⟨a m, delta m⟩ := ⟨hm, rfl, rfl⟩

section
variable (cs : ChartSpec) (v : Verified) (ej : EjectionSpec) (ps : PassageSpec)
include cs v ej ps

private theorem main (hm : m.Ordered)
    (hab : m 1 < 5 * m 0) (hac : 5 * m 0 < m 2)
    (hang : 4 * m.theta .A + m.theta .B ≤ π) :
    π < 5 * m.theta .A + 2 * m.theta .B ∧
    m.first .B + m.second .B < 0 ∧
    (m.second .A + m.second .B = 0 →
      ∀ {dA dB}, m.InDelay (m.post .A) dA → m.InDelay (m.post .B) dB →
        63/128 < a m ∧ delta m < 1/4 ∧
        scale m * (dA + dB) ∈ Ioo (delta m / 4) (delta m)) := by
  let p : Param ℝ := ⟨a m, delta m⟩
  have hp : Realizes m p := wedgeParam hm
  have ha : 1/6 ≤ p.a := by
    rw [hp.a_eq, a, le_div_iff₀ hp.M_pos, M]
    est [hab]
  have hc : 5*p.a * p.δ^3 * p.den < p.num := by
    rw [hp.mass, hp.a_eq, a, c, ← mul_div_assoc]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
      ((div_lt_div_iff_of_pos_right hp.M_pos).2 hac) (pow_pos hp.δ_pos _)) hp.den_pos
  obtain ⟨htest, hr, h⟩ :=
    v.main ⟨ha, hp.a_half⟩ ⟨hp.δ_pos, hp.δ_half⟩ hc (hp.test4_nn cs hang)
  obtain ⟨t, ht, htrack, hd⟩ := hp.tour cs ej ps hr
  obtain ⟨hv, h⟩ := h t ht
  rw [htrack.vB, htrack.vBA] at hv
  refine ⟨hp.test5_out cs htest, hv, fun hs dA dB hA hB => ?_⟩
  have eq := hp.star_test htrack
  rw [hs, zero_mul] at eq
  obtain ⟨a, b, l, u⟩ := h
    (sub_eq_zero.mp ((mul_eq_zero_iff_left hp.factor_pos.ne').mp eq.symm)).symm
  refine ⟨a, b, ?_⟩
  rw [hd hs hA hB, ← hp.δ_eq]
  exact ⟨by est [hp.δ_pos, l], mul_lt_of_lt_one_right hp.δ_pos u⟩

private theorem bounds (hm : m.Ordered)
    (hs : m.second .A + m.second .B = 0) {dA dB : ℝ}
    (hA : m.InDelay (m.post .A) dA) (hB : m.InDelay (m.post .B) dB) :
    63/128 < a m ∧ delta m < 1/4 ∧
      scale m * (dA + dB) ∈ Ioo (delta m / 4) (delta m) := by
  have h := mt (ps.sum_pos hm) (not_lt.mpr hs.le)
  push Not at h
  exact (main cs v ej ps hm h.1 h.2.1 h.2.2).2.2 hs hA hB

private theorem delaySpec : DelaySpec where
  exists_inDelay hm D := by
    obtain ⟨d, f, hf⟩ := (Arc.incoming (D := D) ej ps hm).1
    exact ⟨d, hf.delay⟩
  v_rate hm _ := (Arc.incoming ej ps hm).2.1
  w_rate hm _ := (Arc.incoming ej ps hm).2.2
  alternatives hm hab hac hang := by
    obtain ⟨a, b, _⟩ := main cs v ej ps hm hab hac hang
    exact ⟨a, fun h => b.ne h.2⟩
  positive hm hs _ _ hA hB := by
    rw [← mul_pos_iff_of_pos_left (wedgeParam hm).scale_pos]
    exact (div_pos (wedgeParam hm).δ_pos (by norm_num)).trans
      (bounds cs v ej ps hm hs hA hB).2.2.1
  bounds hm hs _ _ hA hB := by
    obtain ⟨a, b, c⟩ := bounds cs v ej ps hm hs hA hB
    exact ⟨a, b, c, fun _ => Arc.through ps hm.pos hs hA hB⟩

end

/-! ## Sign checks -/

private theorem physical {d} (hd : d ∈ Icc (1/4) (3/4)) :
    Realizes (sample d) (point d) :=
  realizes_wedgeAt (p := point d)
    (show (511:ℝ)/1024 ∈ Ioc 0 (1/2) by constructor <;> norm_num)
    (show d^4 ∈ Ioc 0 (1/3) by constructor <;> est [hd.1, hd.2])

/-! ## Coefficient translation

dLam, dA, ... encode differences per δ³ between reference quantities.
-/

namespace Realizes
variable (hp : Realizes m p)
include hp

private theorem refV : v0 m = p.refV := by
  rw [Param.refV, Param.ur, Param.fr, hp.a_eq, hp.b_eq, hp.δ_eq,
    mul_neg, ← sub_eq_add_neg]
  rfl

private theorem dLam : p.δ^3 * p.dLam = p.lambda - 1 := by
  rw [Param.dLam]
  vector [hp.lambda_sq, add_pos one_pos hp.lambda_pos,
    show p.ci = p.δ^3 * p.D by rfl]

private theorem dA : p.δ^3 * p.dA = p.A - p.a := by
  rw [Param.dA, Param.A]
  vector [add_pos one_pos hp.σ_pos, show p.σ = p.b * (p.δ^3 * p.D) by rfl]

private theorem ds : p.δ^3 * p.dAlpha = 1 - p.δ - p.s0 := by
  rw [hp.s0_eq, Param.dAlpha]
  vector [add_pos one_pos (mul_pos hp.σ_pos hp.δ_pos),
    show p.σ = p.b * (p.δ^3 * p.D) by rfl]

private theorem dM : p.δ^3 * p.dM = p.m p.uF - (p.a + p.b*p.ur) := by
  have u : p.ur^2 = 1 - p.δ := by
    rw [Param.ur, neg_sq, sq_root (sub_pos.mpr hp.δ_lt).le]
  have v : p.ur < 0 := neg_neg_of_pos (root_pos (sub_pos.mpr hp.δ_lt))
  rw [Param.dM, Param.m, Param.b, Param.B]
  vector [hp.dA, hp.ds, hp.uF_sq, u, v.trans (neg_pos.mpr hp.uF_neg)]

private theorem fr_arg : 0 < p.a + p.b * (1-p.δ)^2 := by
  est [hp.a_pos, hp.b_pos]

private theorem fr_pos : 0 < p.fr := root_pos hp.fr_arg

private theorem dF : p.δ^3 * p.dF = root p.f0 - root p.fr := by
  have e : p.fr^2 = p.a + (1-p.a)*(1-p.δ)^2 := sq_root hp.fr_arg.le
  have f : p.f0^2 = p.A + (1-p.A)*p.s0^2 := (hp.f_sq _).trans (p.L_eq _)
  rw [Param.dF, Param.B, ← mul_div_assoc, div_eq_iff
    (mul_pos (add_pos hp.f0_pos hp.fr_pos)
      (add_pos (root_pos hp.f0_pos) (root_pos hp.fr_pos))).ne']
  vector [e, f, sq_root hp.f0_pos.le, sq_root hp.fr_pos.le, hp.ds, hp.dA]

private theorem dV :
    p.δ^3 * p.dV = p.lambda*p.γ*p.vBase - p.refV := by
  rw [Param.dV, Param.refV, Param.vBase, Param.vDen]
  vector [hp.dLam, hp.dM, hp.dF, hp.γ_pos, root_pos hp.f0_pos, root_pos hp.fr_pos]

private theorem δ53 : (p.δ ^ (5/3 : ℝ))^3 = p.δ^5 := by
  rw [← Real.rpow_mul_natCast hp.δ_pos.le]
  norm_num

private theorem base :
    p.δ * cbrt p.δ * p.dV * p.δ ^ (5/3 : ℝ) = p.lambda*p.γ*p.vBase - p.refV := by
  have e : cbrt p.δ * p.δ ^ (5/3 : ℝ) = p.δ^2 := by
    apply cube_strictMono.injective
    dsimp only
    rw [mul_pow, hp.δ53, cube_cbrt]; vector
  vector [e, hp.dV]

private theorem term :
    p.AB * cbrt (p.kF*p.rho^5) / root p.f0 * p.δ ^ (5/3 : ℝ) =
      p.γ * p.β * p.vTerm := by
  have e : cbrt (p.kF*p.rho^5) * p.δ ^ (5/3 : ℝ) = p.α*p.kF*p.yF^2 := by
    apply cube_strictMono.injective
    dsimp only
    rw [mul_pow, hp.δ53, cube_cbrt, mul_pow, pow_right_comm _ 2, p.yF_cube]
    vector [show p.α = p.δ*p.rho by rfl, hp.kF_pos]
  rw [Param.β, Param.vTerm, Param.vDen]
  vector [hp.γ_pos, hp.g_pos, hp.Q_sq, e]

private theorem coeff_eq (cs : ChartSpec) {t : Tour p} (ht : t.Tracks m) :
    t.coeff = coeff m := by
  rw [coeff, hp.refV, ← hp.δ_eq, hp.speed cs, ← ht.vA, ← ht.vBA,
    eq_div_iff (Real.rpow_pos_of_pos hp.δ_pos _).ne']
  simp only [Tour.coeff, Tour.sum, Param.coeff, Tour.vA, Tour.vBA, Param.farV]
  vector [hp.base, hp.term]

end Realizes

/-! ## Assembly -/

private theorem smallSpec (cs : ChartSpec) (v : Verified) (ej : EjectionSpec)
    (ps : PassageSpec) : SmallSpec where
  speed hp := hp.speed cs
  tour hp ha hd := by
    obtain ⟨hr, h⟩ := v.small ⟨ha, hp.a_half⟩ ⟨hp.δ_pos, hd⟩
    obtain ⟨t, ht, he, -⟩ := hp.tour cs ej ps hr
    exact ⟨hr, t, ht, (h t ht).1, he, hp.coeff_eq cs he⟩

public theorem results (cs : ChartSpec) (v : Verified) (ej : EjectionSpec) (ps : PassageSpec) :
    VFiniteSpec ∧ SmallSpec := by
  have sm := smallSpec cs v ej ps
  refine ⟨⟨delaySpec cs v ej ps, ?_, ?_, ?_⟩, sm⟩
  · intro _ hd
    exact ⟨(physical hd).ordered, (physical hd).δ_eq.symm⟩
  · refine ⟨?_, ?_, ?_⟩
    · have hp := physical (d := 1/4) (by constructor <;> norm_num)
      obtain ⟨t, ht, he, -⟩ := hp.tour cs ej ps v.sign1.1
      exact (hp.signs cs he).1.mpr (v.sign1.2 t ht)
    · have hp := physical (d := 5/8) (by constructor <;> norm_num)
      obtain ⟨t, ht, he, -⟩ := hp.tour cs ej ps v.sign2.1
      exact (hp.signs cs he).2.mpr (v.sign2.2 t ht)
    · have hp := physical (d := 3/4) (by constructor <;> norm_num)
      obtain ⟨t, ht, he, -⟩ := hp.tour cs ej ps v.sign3.1
      exact (hp.signs cs he).1.mpr (v.sign3.2 t ht)
  · intro m hm ha hd
    have hp := wedgeParam hm
    obtain ⟨-, t, ht, -, -, he⟩ := sm.tour hp ha hd
    rw [← he]
    exact ((v.small ⟨ha, hp.a_half⟩ ⟨hp.δ_pos, hd⟩).2 t ht).2

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay
