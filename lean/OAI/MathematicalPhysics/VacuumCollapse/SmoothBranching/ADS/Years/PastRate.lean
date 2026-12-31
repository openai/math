module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Config
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Scales and timing of the long reversal

Conventions of ADS §§X, Y (especially Y setup).
The time variable `t` increases **backwards**, evolving the launch
data towards the regular slice. It's placed on a long circle for
the variational analysis. We have:

* Full run `fullT`, or shorter duration `tT`.
* Slow time `slow t`, equal to `sigma * t` near the slab.
* Expected size `mu t`, growing like `m * exp(g * slow t)`.
* Frequency envelope `P t`, decaying to `m^(-gam) * N^b`.
* Estimate weight `W t`, reciprocal of `mu t` but with
  a terminal suppression. Here we make the suppression
  superpolynomial at the far end.
* Padding scale `L`.

We define them periodically, with extension satisfying similar
bounds. Here are the definitions, positivity and some basic
formulas. More estimates separately.

* `[Horizon]` carries `tT`. Its admissibility is not assumed.
* The pump timing is supplied separately as `Tempo`.
* These and `Moment` are internal inputs.
* External versions: `Span` carries an arbitrary `Horizon` sequence;
  `Pace` the tempo sequence. So `[Span] [Pace] [UIdx]` have the inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra
open scoped Real ContDiff

/-! ### Space of probing/unstable parameters -/

/-- Dimension parameter. -/
class Dial where
  size : ℕ

abbrev Dial.V [Dial] := EuclideanSpace ℝ (Fin Dial.size)

/-! ### Fixed step with square derivative -/

namespace Ramp

open Real (smoothTransition)

def bump (x : ℝ) := smoothTransition x * smoothTransition (1 - x)
def mass : ℝ := ∫ x in (0 : ℝ)..1, bump x ^ 2
def step (x : ℝ) : ℝ := (∫ y in (0 : ℝ)..x, bump y ^ 2) / mass
def root (x : ℝ) : ℝ := bump x / Real.sqrt mass

theorem bump_smooth : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

private theorem cont : Continuous fun x => bump x ^ 2 := bump_smooth.continuous.pow 2

theorem mass_pos : 0 < mass :=
  intervalIntegral.integral_pos zero_lt_one cont.continuousOn (fun _ _ => sq_nonneg _) <|
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, pow_pos (mul_pos
      (Real.smoothTransition.pos_of_pos (by norm_num))
      (Real.smoothTransition.pos_of_pos (by norm_num))) _⟩

theorem step_deriv (x : ℝ) : HasDerivAt step (root x ^ 2) x := by
  rw [root, div_pow, Real.sq_sqrt mass_pos.le]
  exact (intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable 0 x)
    (cont.stronglyMeasurableAtFilter ..) cont.continuousAt).div_const mass

theorem root_smooth : ContDiff ℝ ∞ root := bump_smooth.div_const _

theorem step_smooth : ContDiff ℝ ∞ step := by
  rw [contDiff_infty_iff_deriv, funext fun x => (step_deriv x).deriv]
  exact ⟨fun x => (step_deriv x).differentiableAt, root_smooth.pow 2⟩

variable {x y : ℝ}

theorem bump_zero (hx : x ≤ 0 ∨ 1 ≤ x) : bump x = 0 := hx.elim
  (fun h => by rw [bump, Real.smoothTransition.zero_of_nonpos h, zero_mul])
  (fun h => by rw [bump, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), mul_zero])

theorem root_zero (hx : x ≤ 0 ∨ 1 ≤ x) : root x = 0 := by
  rw [root, bump_zero hx, zero_div]

private theorem int_zero (hxy : x ≤ y) (h : y ≤ 0 ∨ 1 ≤ x) :
    (∫ t in x..y, bump t ^ 2) = 0 := by
  have hh : Set.EqOn (fun t => bump t ^ 2) (fun _ => 0) (Set.uIcc x y) := by
    rw [Set.uIcc_of_le hxy]
    intro t ht
    change bump t ^ 2 = 0
    rw [bump_zero (h.imp ht.2.trans (·.trans ht.1)), zero_pow (by decide : 2 ≠ 0)]
  rw [intervalIntegral.integral_congr hh]
  simp

theorem step_zero (hx : x ≤ 0) : step x = 0 := by
  rw [step, intervalIntegral.integral_symm, int_zero hx (.inl le_rfl), neg_zero, zero_div]

theorem step_one (hx : 1 ≤ x) : step x = 1 := by
  rw [step, ← intervalIntegral.integral_add_adjacent_intervals
    (cont.intervalIntegrable 0 1) (cont.intervalIntegrable 1 x),
    int_zero hx (.inr le_rfl), add_zero]
  exact div_self mass_pos.ne'

theorem step_mono : Monotone step := by
  intro x y h
  unfold step
  refine div_le_div_of_nonneg_right ?_ mass_pos.le
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cont.intervalIntegrable 0 x) (cont.intervalIntegrable x y)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg h fun _ _ => sq_nonneg _)

theorem step_nonneg (x : ℝ) : 0 ≤ step x :=
  (le_total x 0).elim (fun h => (step_zero h).ge)
    (fun h => (step_zero le_rfl).ge.trans (step_mono h))

theorem step_le_one (x : ℝ) : step x ≤ 1 :=
  (le_total 1 x).elim (fun h => (step_one h).le)
    (fun h => (step_mono h).trans (step_one le_rfl).le)

end Ramp

/-! ### Timing inputs -/

/-- Duration for a reversal. -/
class Horizon where
  tT : ℝ

export Horizon (tT)

/-- Two rates: slow speed and growth. -/
class Tempo where
  sigma : ℝ
  g : ℝ

export Tempo (sigma g)

class Span where
  horizon [UIdx] : Horizon

/-- Indexed also by the scene to streamline taking diagonals. -/
class Pace [Request] [Design] [Scene] where
  tempo [UIdx] : Tempo

attribute [instance_reducible, instance] Span.horizon

/-- Synthesize Scene before synthesizing Pace. -/
instance [Request] [Design] [Scene] [Pace] [UIdx] : Tempo := Pace.tempo

variable [Request] [Design]

/-! ### Rates

Listed in slot order. -/

/-- Classical top order. -/
def D : ℕ := c 2
/-- Gap in full duration. -/
def gam : ℝ := 1 / (c 3 : ℝ)
/-- Medium-frequency threshold exponent. -/
def zed : ℝ := 1 / (c 6.9 : ℝ)
/-- Exponent setting the expansion parameter `N`. -/
def alpha : ℝ := 1 / (c 7 : ℝ)
/-- Allowance for angular growth. -/
def iota : ℝ := 1 / (c 8 : ℝ)
/-- Length exponent of the early window. -/
def chi : ℝ := 1 / (c 181 : ℝ)
/-- Gain in front approximation. -/
def eps : ℝ := 1 / (c 182 : ℝ)
/-- Gain for pointwise physical estimates. -/
def kap : ℝ := 1 / (c 183 : ℝ)
/-- Bootstrap size exponent. -/
def eta : ℝ := 1 / (c 184 : ℝ)
/-- Frequency envelope allowance. -/
def b : ℝ := 1 / (c 185 : ℝ)

theorem D_pos : 0 < D := c_pos (by decide)

private theorem rate_pos {q : ℚ} (hq : Slot.Coarse q) : 0 < 1 / (c q : ℝ) :=
  one_div_pos.mpr (Nat.cast_pos.mpr (c_pos hq))

theorem gam_pos : 0 < gam := rate_pos (by decide)
theorem zed_pos : 0 < zed := rate_pos (by norm_num [Slot.Coarse, Slot.Valid]; decide)
theorem alpha_pos : 0 < alpha := rate_pos (by decide)
theorem iota_pos : 0 < iota := rate_pos (by decide)
theorem chi_pos : 0 < chi := rate_pos (by decide)
theorem eps_pos : 0 < eps := rate_pos (by decide)
theorem kap_pos : 0 < kap := rate_pos (by decide)
theorem eta_pos : 0 < eta := rate_pos (by decide)
theorem b_pos : 0 < b := rate_pos (by decide)

section Circle
variable [Moment]

def N : ℝ := m ^ (-alpha)
def L : ℝ := d ^ (-10 : ℝ)

/-- Radius of the time circle. A positive integer. -/
def Yradius : ℝ := ↑⌈M ^ (-1.01 : ℝ)⌉₊
def Yperiod : ℝ := 2 * π * Yradius

theorem N_pos : 0 < N := Real.rpow_pos_of_pos m_pos _
theorem L_pos : 0 < L := Real.rpow_pos_of_pos d_pos _
theorem one_le_Yradius : 1 ≤ Yradius :=
  Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos M_pos _))

theorem Yperiod_pos : 0 < Yperiod :=
  mul_pos (mul_pos zero_lt_two Real.pi_pos) (zero_lt_one.trans_le one_le_Yradius)

/-- Recentering time to the middle fundamental interval. -/
def foldTime (t : ℝ) : ℝ := toIcoMod Yperiod_pos (-(Yperiod / 2)) t

theorem foldTime_periodic : Function.Periodic foldTime Yperiod :=
  toIcoMod_periodic _ _

theorem foldTime_eq {t : ℝ} (ht : |t| < Yperiod / 2) : foldTime t = t := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp ht
  exact (toIcoMod_eq_self _).mpr ⟨h₁.le, by linarith only [h₂]⟩

end Circle

section Timing
variable [Moment] [Tempo] [Horizon]

/-! ### Duration and padding intervals -/

def fullT : ℝ := ((1 - gam) * (-Real.log m)) / sigma

def TimeOK : Prop := 10 * L ≤ tT ∧ tT ≤ fullT

/-- Slab including padding used for classical fields. -/
def history : Set ℝ := Set.Icc (-L) (tT + 2 * L)

/-- A larger interval where extension has the standard formula. -/
def hearth : Set ℝ := Set.Icc (-4 * L) (tT + 3 * L)

/-! ### Periodic scales

`dropOff` suppresses `W` after terminal time, but lifts again
before the extension of `slow` resets to zero.
-/

def slowLine (t : ℝ) : ℝ :=
  sigma * t * Ramp.step ((t + 5 * L) / L) * Ramp.step ((tT + 7 * L - t) / L)

def slow (t : ℝ) : ℝ := slowLine (foldTime t)

def P (t : ℝ) : ℝ :=
  N ^ b * m ^ (-gam) * Real.exp (sigma * tT - slow t)

def mu (t : ℝ) : ℝ := m * Real.exp (g * slow t)

def dropLine (t : ℝ) : ℝ :=
  d⁻¹ * (Ramp.step ((t - tT) / L) - Ramp.step ((t - tT) / L - 4))

def dropOff (t : ℝ) : ℝ := dropLine (foldTime t)

def W (t : ℝ) : ℝ := (mu t)⁻¹ * Real.exp (-dropOff t)

/-- Amplitude, for a bound which stays useful even in the terminal taper. -/
def amp (t : ℝ) : ℝ := min (W t)⁻¹ (mu t * P t ^ (D + 500))

theorem P_pos (t : ℝ) : 0 < P t :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos N_pos _) (Real.rpow_pos_of_pos m_pos _))
    (Real.exp_pos _)

theorem mu_pos (t : ℝ) : 0 < mu t := mul_pos m_pos (Real.exp_pos _)

theorem W_pos (t : ℝ) : 0 < W t := mul_pos (inv_pos.mpr (mu_pos _)) (Real.exp_pos _)

theorem amp_pos (t : ℝ) : 0 < amp t :=
  lt_min (inv_pos.mpr (W_pos _)) (mul_pos (mu_pos _) (pow_pos (P_pos _) _))

theorem slow_periodic : Function.Periodic slow Yperiod := foldTime_periodic.comp slowLine

theorem P_periodic : Function.Periodic P Yperiod := fun t => by
  unfold P
  rw [slow_periodic t]

theorem mu_periodic : Function.Periodic mu Yperiod := fun t => by
  unfold mu
  rw [slow_periodic t]

omit [Tempo] in
theorem dropOff_periodic : Function.Periodic dropOff Yperiod := foldTime_periodic.comp dropLine

theorem W_periodic : Function.Periodic W Yperiod := fun t => by
  unfold W
  rw [mu_periodic t, dropOff_periodic t]

theorem amp_periodic : Function.Periodic amp Yperiod := fun t => by
  unfold amp
  rw [W_periodic t, mu_periodic t, P_periodic t]

omit [Tempo] in
theorem dropLine_nonneg (t : ℝ) : 0 ≤ dropLine t :=
  mul_nonneg (inv_pos.mpr d_pos).le
    (sub_nonneg.mpr (Ramp.step_mono (sub_le_self _ (by norm_num))))

omit [Tempo] in
theorem dropOff_nonneg (t : ℝ) : 0 ≤ dropOff t := dropLine_nonneg _

theorem W_le (t : ℝ) : W t ≤ (mu t)⁻¹ :=
  mul_le_of_le_one_right (inv_pos.mpr (mu_pos _)).le <|
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (dropOff_nonneg _))

omit [Tempo] in
theorem history_subset : history ⊆ hearth :=
  Set.Icc_subset_Icc (by linarith only [L_pos]) (by linarith only [L_pos])

/-! ### Agreement on the slab, regularity -/

/-- Room in the circle (holds for admissible durations, eventually). -/
def Room : Prop := 0 < tT ∧ tT + 7 * L < Yperiod / 4

omit [Tempo] in
theorem dropLine_zero {t : ℝ} (h : t ≤ tT ∨ tT + 5 * L ≤ t) : dropLine t = 0 := by
  unfold dropLine
  rcases h with h | h
  · have hh : (t - tT) / L ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) L_pos.le
    rw [Ramp.step_zero hh, Ramp.step_zero (by linarith only [hh]), sub_zero, mul_zero]
  · have hh : 5 ≤ (t - tT) / L := (le_div_iff₀ L_pos).mpr (by linarith only [h])
    rw [Ramp.step_one (by linarith only [hh]), Ramp.step_one (by linarith only [hh]),
      sub_self, mul_zero]

theorem slowLine_zero {t : ℝ} (h : t ≤ -(5 * L) ∨ tT + 7 * L ≤ t) : slowLine t = 0 := by
  unfold slowLine
  rcases h with h | h
  · have hh : (t + 5 * L) / L ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith only [h]) L_pos.le
    rw [Ramp.step_zero hh, mul_zero, zero_mul]
  · rw [Ramp.step_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) L_pos.le), mul_zero]

theorem slowLine_eq {t : ℝ} (ht : -4 * L ≤ t) (ht' : t ≤ tT + 6 * L) :
    slowLine t = sigma * t := by
  have h₁ : 1 ≤ (t + 5 * L) / L := (le_div_iff₀ L_pos).mpr (by linarith only [ht])
  have h₂ : 1 ≤ (tT + 7 * L - t) / L := (le_div_iff₀ L_pos).mpr (by linarith only [ht'])
  rw [slowLine, Ramp.step_one h₁, Ramp.step_one h₂, mul_one, mul_one]

variable {t : ℝ}

omit [Tempo] in
theorem Room.fold_eq (h : Room) (ht : t ∈ hearth) : foldTime t = t :=
  foldTime_eq (abs_lt.mpr ⟨by linarith only [ht.1, h.1, h.2, L_pos],
    by linarith only [ht.2, h.1, h.2, L_pos]⟩)

theorem Room.slow_eq (h : Room) (ht : t ∈ hearth) : slow t = sigma * t := by
  rw [slow, h.fold_eq ht, slowLine_eq ht.1 (by linarith only [ht.2, L_pos])]

omit [Tempo] in
theorem Room.drop_eq (h : Room) (ht : t ∈ hearth) :
    dropOff t = d⁻¹ * Ramp.step ((t - tT) / L) := by
  have hh : (t - tT) / L ≤ 4 := (div_le_iff₀ L_pos).mpr (by linarith only [ht.2, L_pos])
  rw [dropOff, h.fold_eq ht, dropLine, Ramp.step_zero (sub_nonpos.mpr hh), sub_zero]

theorem Room.W_eq (h : Room) (ht : t ∈ hearth) (ht' : t ≤ tT) :
    W t = (mu t)⁻¹ := by
  rw [W, dropOff, h.fold_eq ht, dropLine_zero (.inl ht'), neg_zero, Real.exp_zero, mul_one]

end Timing

/-- Vary both duration and time. -/
def along (f : [Horizon] → ℝ → ℝ) (p : ℝ × ℝ) : ℝ := @f ⟨p.1⟩ p.2

section Smooth
variable [Moment]

open Filter
open scoped Topology

theorem foldTime_bound (t : ℝ) : |foldTime t| ≤ Yperiod / 2 := by
  have h := toIcoMod_mem_Ico Yperiod_pos (-(Yperiod / 2)) t
  unfold foldTime
  exact abs_le.mpr ⟨h.1, by linarith only [h.2]⟩

theorem fold_support (f : ℝ → ℝ)
    (hf : ∀ t, t ≤ -(Yperiod / 4) ∨ Yperiod / 4 ≤ t → f t = 0)
    (t : ℝ) (ht : |t| < 3 * Yperiod / 4) :
    f (foldTime t) = f t := by
  obtain ⟨hl, hr⟩ := abs_lt.mp ht
  rcases lt_or_ge t (-(Yperiod / 2)) with h | h
  · rw [← foldTime_periodic t,
      foldTime_eq (abs_lt.mpr ⟨by linarith only [hl, h], by linarith only [h]⟩),
      hf _ (.inr (by linarith only [hl])), hf _ (.inl (by linarith only [hl, h]))]
  rcases lt_or_ge t (Yperiod / 2) with h' | h'
  · unfold foldTime
    rw [(toIcoMod_eq_self _).mpr ⟨h, by linarith only [h']⟩]
  · unfold foldTime
    rw [← toIcoMod_sub,
      (toIcoMod_eq_self _).mpr ⟨by linarith only [h'], by linarith only [h', hr]⟩,
      hf _ (.inl (by linarith only [hr])), hf _ (.inr (by linarith only [h', hr]))]

private theorem cont_fold [Horizon] (h : Room)
    (f : [Horizon] → ℝ → ℝ)
    (hf : ∀ [Horizon], Room → ∀ t, t ≤ -(Yperiod / 4) ∨ Yperiod / 4 ≤ t → f t = 0)
    (hs : ContDiff ℝ ∞ (along f))
    (t : ℝ) :
    ContDiffAt ℝ ∞ (along fun u => f (foldTime u)) (tT, t) := by
  let k := toIcoDiv Yperiod_pos (-(Yperiod / 2)) t
  have hg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1, p.2 - k • Yperiod)) :=
    contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  apply (hs.comp hg).contDiffAt.congr_of_eventuallyEq
  have h₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (tT, t), 0 < p.1 :=
    continuousAt_const.eventually_lt continuousAt_fst h.1
  have h₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (tT, t), p.1 + 7 * L < Yperiod / 4 :=
    (continuousAt_fst.add continuousAt_const).eventually_lt continuousAt_const h.2
  have h₃ : ∀ᶠ p : ℝ × ℝ in 𝓝 (tT, t), |p.2 - k • Yperiod| < 3 * Yperiod / 4 := by
    refine (continuousAt_snd.sub continuousAt_const).abs.eventually_lt continuousAt_const ?_
    change |t - k • Yperiod| < _
    unfold k
    rw [self_sub_toIcoDiv_zsmul]
    exact (foldTime_bound t).trans_lt (by linarith only [Yperiod_pos])
  filter_upwards [h₁, h₂, h₃] with p hp hp' hg
  let : Horizon := ⟨p.1⟩
  change f (foldTime p.2) = f (p.2 - k • Yperiod)
  rw [← fold_support f (hf ⟨hp, hp'⟩) _ hg]
  unfold foldTime
  rw [toIcoMod_sub_zsmul]

variable [Horizon]

namespace Room

theorem dropOff_cd (h : Room) (t : ℝ) :
    ContDiffAt ℝ ∞ (along dropOff) (tT, t) := by
  refine cont_fold h dropLine ?_ ?_ t
  · intro _ hr u hu
    exact dropLine_zero (hu.imp (fun hu => by linarith only [hu, hr.1, Yperiod_pos])
      (fun hu => by linarith only [hu, hr.2, L_pos]))
  · have g : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2 - p.1) / L) :=
      (contDiff_snd.sub contDiff_fst).div_const L
    exact (contDiff_const (c := d⁻¹)).mul <| (Ramp.step_smooth.comp g).sub
      (Ramp.step_smooth.comp (g.sub (contDiff_const (c := 4))))

variable [Tempo]

theorem slow_cd (h : Room) (t : ℝ) :
    ContDiffAt ℝ ∞ (along slow) (tT, t) := by
  refine cont_fold h slowLine ?_ ?_ t
  · intro _ hr u hu
    exact slowLine_zero (hu.imp (fun hu => by linarith only [hu, hr.1, hr.2, L_pos])
      (fun hu => hr.2.le.trans hu))
  · have g : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2 + 5 * L) / L) :=
      (contDiff_snd.add contDiff_const).div_const L
    have g' : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1 + 7 * L - p.2) / L) :=
      ((contDiff_fst.add contDiff_const).sub contDiff_snd).div_const L
    exact (((contDiff_const (c := sigma)).mul contDiff_snd).mul
      (Ramp.step_smooth.comp g)).mul (Ramp.step_smooth.comp g')

theorem P_cd (h : Room) (t : ℝ) :
    ContDiffAt ℝ ∞ (along P) (tT, t) :=
  (contDiffAt_const (c := N ^ b * m ^ (-gam))).mul <|
    (((contDiffAt_const (c := sigma)).mul contDiffAt_fst).sub (h.slow_cd t)).exp

theorem mu_cd (h : Room) (t : ℝ) :
    ContDiffAt ℝ ∞ (along mu) (tT, t) :=
  (contDiffAt_const (c := m)).mul ((contDiffAt_const (c := g)).mul (h.slow_cd t)).exp

theorem W_cd (h : Room) (t : ℝ) :
    ContDiffAt ℝ ∞ (along W) (tT, t) :=
  ((h.mu_cd t).inv (mu_pos t).ne').mul (h.dropOff_cd t).neg.exp

end Room
end Smooth

variable [Scene] [Pace]

class PaceOK : Prop where
  speed : ∃ q : ℝ, Ev (M * d ^ q ≤ sigma ∧ sigma ≤ M * d ^ (-q))
  rate : Ev (0.89 < g ∧ g < 0.954)

class GoodSpan [Span] : Prop where
  timeOK : Ev TimeOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years
