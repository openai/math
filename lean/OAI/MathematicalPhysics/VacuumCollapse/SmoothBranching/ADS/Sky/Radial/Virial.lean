module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Zone.Guard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Photon.Stable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Two radial virials

This file proves a ring localization criterion (cf. ADS `zphoton`):
if a causal geodesic in the all-time exterior has finite forward
affine length and unbounded coordinate time, it must eventually
remain near radius 3.

We make no quantitative assumptions near radius 3. Instead
we construct a virial on each side of the ring. We express
sufficient conditions on the geometry as pointwise inequalities.
* Inside 3 we use radial concavity and horizon redshift together.
* Outside 3 we use the conformal scale as a global convexity function,
  building a virial taking values in an angle bounded above, yet
  growing at a definite rate per coordinate time. For timelike
  geodesics there is a correction depending on remaining affine length.

`ceiling` combines this criterion with the stability hypothesis
for the photon ring.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Radial

set_option autoImplicit false
noncomputable section

open SmoothBranching.Extensions
open Zone Real _root_.Filter _root_.Set
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise

/-! ## Virial principle -/

structure Turns (ψ w z : ℝ → ℝ) (t : ℝ) : Prop where
  continuous : ContinuousAt ψ t
  signs (hp : 0 < ψ t) :
    ∃ d v u, HasDerivAt ψ d t ∧ HasDerivAt w v t ∧ HasDerivAt z u t ∧
      (0 < w t → 0 < d) ∧ (d = 0 → w t = 0) ∧ 0 < v ∧ u < v

lemma rises {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Icc a b, ∃ d, HasDerivAt f d t ∧ (a < t → 0 < d)) : f a < f b := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) ?_ ?_
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  · intro t ht
    obtain ⟨_, hd, -⟩ := h t ht
    exact hd.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨_, hd, hp⟩ := h t (interior_subset ht)
    rw [hd.deriv]
    rw [interior_Icc] at ht
    exact hp ht.1

lemma no_max {ψ w z : ℝ → ℝ} {x : ℝ}
    (hh : ∀ᶠ t in 𝓝 x, Turns ψ w z t)
    (hp : 0 < ψ x) (hm : IsLocalMax ψ x) : False := by
  obtain ⟨_, _, _, hd, -, -, -, he, -⟩ := hh.self_of_nhds.signs hp
  replace he := he (hm.hasDerivAt_eq_zero hd)
  have hloc : ∀ᶠ t in 𝓝 x, Turns ψ w z t ∧ 0 < ψ t ∧ ψ t ≤ ψ x :=
    hh.and ((hh.self_of_nhds.continuous.eventually (lt_mem_nhds hp)).and hm)
  obtain ⟨b, hb, hall⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (nhdsWithin_le_nhds hloc)
  refine (hall (right_mem_Icc.mpr hb.le)).2.2.not_gt (rises hb fun t ht => ?_)
  obtain ⟨_, _, _, hψ, -, -, hpos, -⟩ := (hall ht).1.signs (hall ht).2.1
  refine ⟨_, hψ, fun ht' => hpos (he ▸ rises (f := w) ht' fun s hs => ?_)⟩
  obtain ⟨h, hs', -⟩ := hall (show s ∈ Icc x b from ⟨hs.1, hs.2.trans ht.2⟩)
  obtain ⟨_, _, _, -, hw, -, -, -, hv, -⟩ := h.signs hs'
  exact ⟨_, hw, fun _ => hv⟩

lemma eventually_nonpos {ψ w z : ℝ → ℝ} {b : ℝ}
    (ht : ∀ᶠ t in 𝓝[<] b, Turns ψ w z t)
    (hz : Tendsto z (𝓝[<] b) atTop)
    (bound : (∀ ε > 0, ∀ᶠ t in 𝓝[<] b, ψ t ≤ ε) ∨
      ∃ M, ∀ᶠ t in 𝓝[<] b, w t ≤ M) :
    ∀ᶠ t in 𝓝[<] b, ψ t ≤ 0 := by
  have hf : ∃ᶠ t in 𝓝[<] b, ψ t ≤ 0 := by
    by_contra! hp
    have hw (M : ℝ) : ∀ᶠ t in 𝓝[<] b, M < w t := by
      obtain ⟨a, ha, hall⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp (ht.and hp)
      filter_upwards [Ioo_mem_nhdsLT ha, hz.eventually (eventually_ge_atTop (M + z a - w a))]
        with t ht' hz'
      have hlt : w a - z a < w t - z t := by
        apply rises (f := fun s => w s - z s) ht'.1
        intro s hs
        obtain ⟨h, hs'⟩ := hall (show s ∈ Ico a b from ⟨hs.1, hs.2.trans_lt ht'.2⟩)
        obtain ⟨_, _, _, -, hw', hz'', -, -, -, hu⟩ := h.signs hs'
        exact ⟨_, hw'.sub hz'', fun _ => sub_pos.mpr hu⟩
      linarith
    rcases bound with bd|⟨M, bd⟩
    · obtain ⟨a, ha, hall⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp (ht.and (hp.and (hw 0)))
      obtain ⟨t, ht', hin⟩ := ((bd (ψ a) (hall ⟨le_rfl, ha⟩).2.1).and (Ioo_mem_nhdsLT ha)).exists
      refine ht'.not_gt (rises hin.1 fun s hs => ?_)
      obtain ⟨h, hs', hs''⟩ := hall (show s ∈ Ico a b from ⟨hs.1, hs.2.trans_lt hin.2⟩)
      obtain ⟨_, _, _, hd, -, -, hu, -⟩ := h.signs hs'
      exact ⟨_, hd, fun _ => hu hs''⟩
    · obtain ⟨_, hb, hlt⟩ := (bd.and (hw M)).exists
      exact hb.not_gt hlt

  obtain ⟨a, ha, hall⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
  obtain ⟨l, hle, hl⟩ := (hf.and_eventually (Ioo_mem_nhdsLT ha)).exists
  filter_upwards [Ioo_mem_nhdsLT hl.2] with t hin
  by_contra! hp
  obtain ⟨r, hre, hr⟩ := (hf.and_eventually (Ioo_mem_nhdsLT hin.2)).exists
  have htin : t ∈ Icc l r := ⟨hin.1.le, hr.1.le⟩
  have hu {s : ℝ} (hs : s ∈ Icc l r) : Turns ψ w z s :=
    hall ⟨hl.1.trans_le hs.1, hs.2.trans_lt hr.2⟩
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨_, htin⟩
    (show ContinuousOn ψ _ from fun s hs => (hu hs).continuous.continuousWithinAt)
  have hxp := hp.trans_le (hm htin)
  have hn : Icc l r ∈ 𝓝 x := Icc_mem_nhds
    (hx.1.lt_of_ne (fun he => hle.not_gt (he.symm ▸ hxp)))
    (hx.2.lt_of_ne (fun he => hre.not_gt (he ▸ hxp)))
  exact no_max (w := w) (z := z) (mem_of_superset hn (fun _ => hu)) hxp (hm.isLocalMax hn)

/-! ## Pointwise tests -/

@[expose] public section

/-- Second derivative of the scale factor `sec x` divided by the factor. -/
def scaleAccel (x d d' : ℝ) : ℝ :=
  (1 + 2 * tan x ^ 2) * d ^ 2 + tan x * d'

/-- Virial inequalities: `μ` negative norm-squared (physical),
`x` radial coordinate with derivatives `d d'`, `u` (positive)
coordinate time speed, `e` compact energy with derivative
`f - 2 * tan x * d * e`.

Lower region: positive virial derivative by redshift and
radial concavity. Upper: positive `e`; after scale and
timelike corrections, positive derivative of a bounded angle. -/
structure Tests (m μ x d d' u u' e f : ℝ) : Prop where
  lower (hl : x / m < 2.91) :
    u ^ 2 < d / m * (u + 2 * d) - (2.91 - x / m) * (u' + 2 * d') - 100 * d'
  energy (hh : 3.04 < x / m) : 0 < e
  upper (hh : 3.04 < x / m) {α : ℝ} (hα : α ^ 2 ≤ m ^ 2 * μ) :
    let A := tan x * d + α
    m * u * (e ^ 2 + A ^ 2) <
      e * (scaleAccel x d d' + 4 * μ + A ^ 2 - α ^ 2) - A * f

end

structure Step (m μ : ℝ) (x T d u e : ℝ → ℝ) (t : ℝ) : Prop where
  loc : x t ∈ Ioo 0 (π / 2)
  speed : 0 < u t
  dx : HasDerivAt x (d t) t
  dt : HasDerivAt T (u t) t
  ode : ∃ d' u' f, HasDerivAt d d' t ∧ HasDerivAt u u' t ∧
    HasDerivAt e (f - 2 * tan (x t) * d t * e t) t ∧
    Tests m μ (x t) (d t) d' (u t) u' (e t) f

section
variable {m μ b : ℝ} {x T d u e : ℝ → ℝ}

lemma lower (hm : 0 < m) (ht : ∀ᶠ t in 𝓝[<] b, Step m μ x T d u e t)
    (hl : Tendsto T (𝓝[<] b) atTop) :
    ∀ᶠ t in 𝓝[<] b, 2.91 ≤ x t / m := by
  let B (t : ℝ) := Real.exp (-(T t + 2 * x t) / (100 * m))
  let ψ (t : ℝ) := (2.91 - x t / m) * B t
  let w (t : ℝ) := -100 * d t - (2.91 - x t / m) * (u t + 2 * d t)
  have hturn : ∀ᶠ t in 𝓝[<] b, Turns ψ w (fun t => T t - t) t := by
    filter_upwards [ht] with t h
    have hL := (h.dx.div_const m).const_sub 2.91
    have hψ : HasDerivAt ψ (w t * B t / (100 * m)) t := by
      refine (hL.mul (((h.dt.add (h.dx.const_mul 2)).neg.div_const (100 * m)).exp)).congr_deriv ?_
      simp only [B, w, Pi.add_apply, Pi.neg_apply]
      ring
    refine ⟨hψ.continuousAt, fun hp => ?_⟩
    have hr := sub_pos.mp (pos_of_mul_pos_left hp (Real.exp_pos _).le)
    obtain ⟨d', u', f, hd, hu, -, htest⟩ := h.ode
    refine ⟨_, _, _, hψ, (hd.const_mul (-100)).sub (hL.mul (hu.add (hd.const_mul 2))),
      h.dt.sub (hasDerivAt_id' t), fun hwt => by dsimp [B]; positivity, ?_, ?_, ?_⟩
    · simp [B, hm.ne']
    · linarith only [sq_nonneg (u t), htest.lower hr]
    · linarith only [sq_nonneg (u t - 1 / 2), htest.lower hr]
  have hz : Tendsto (fun t => T t - t) (𝓝[<] b) atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [self_mem_nhdsWithin, hl.eventually (eventually_ge_atTop (M + b))]
      with t (ht' : t < b) hu
    linarith
  have hTx : Tendsto (fun t => T t + 2 * x t) (𝓝[<] b) atTop := by
    refine tendsto_atTop_mono' _ ?_ hl
    filter_upwards [ht] with t h using le_add_of_nonneg_right (by have := h.loc.1; positivity)
  have hB : Tendsto B (𝓝[<] b) (𝓝 0) :=
    tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp hTx).atBot_div_const (by positivity))
  have bd (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t in 𝓝[<] b, ψ t ≤ ε := by
    filter_upwards [ht, hB.eventually (gt_mem_nhds (show 0 < ε / 2.91 by positivity))]
      with t h hb
    exact (mul_le_mul_of_nonneg_right (sub_le_self 2.91 (div_nonneg h.loc.1.le hm.le))
      (show 0 ≤ B t from (Real.exp_pos _).le)).trans
      ((lt_div_iff₀' (by norm_num : (0 : ℝ) < 2.91)).mp hb).le
  filter_upwards [eventually_nonpos hturn hz (Or.inl bd)] with t h
  by_contra! hr
  exact h.not_gt (mul_pos (sub_pos.mpr hr) (Real.exp_pos _))

lemma angle_deriv {A E : ℝ → ℝ} {t A' E' : ℝ}
    (ha : HasDerivAt A A' t) (he : HasDerivAt E E' t) (hp : 0 < E t) :
    HasDerivAt (fun s => arctan (A s / E s))
      ((A' * E t - A t * E') / (E t ^ 2 + A t ^ 2)) t := by
  refine (ha.div he hp.ne').arctan.congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp

lemma tan_deriv {a : ℝ} (h : cos a ≠ 0) : HasDerivAt tan (1 + tan a ^ 2) a := by
  refine (hasDerivAt_tan h).congr_deriv ?_
  rw [tan_eq_sin_div_cos]
  field_simp
  linarith only [sin_sq_add_cos_sq a]

lemma cos_pos {a : ℝ} (ha : a ∈ Ioo 0 (π / 2)) : 0 < cos a :=
  cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (ha.1.trans ha.2)).trans ha.1, ha.2⟩

lemma upper_step (hm : 0 < m) (L t : ℝ) (h : Step m μ x T d u e t)
    (hα : (4 * μ * (t - b)) ^ 2 ≤ m ^ 2 * μ)
    (hr : L < -log (cos (x t)) + 2 * μ * (t - b) ^ 2 → 3.04 < x t / m) :
    Turns
      (fun s => -log (cos (x s)) + 2 * μ * (s - b) ^ 2 - L)
      (fun s => arctan ((tan (x s) * d s + 4 * μ * (s - b)) / e s))
      (fun s => m * T s) t := by
  let α (s : ℝ) := 4 * μ * (s - b)
  let A (s : ℝ) := tan (x s) * d s + α s
  have hc := cos_pos h.loc
  have hb := (hasDerivAt_id' t).sub_const b
  have hψ : HasDerivAt (fun s => -log (cos (x s)) + 2 * μ * (s - b) ^ 2 - L) (A t) t := by
    refine (((h.dx.cos.log hc.ne').neg.add ((hb.pow 2).const_mul (2 * μ))).sub_const L).congr_deriv ?_
    simp only [A, α, tan_eq_sin_div_cos]
    ring
  refine ⟨hψ.continuousAt, fun hp => ?_⟩
  have hrt := hr (sub_pos.mp hp)
  obtain ⟨d', u', f, hd, -, he', tests⟩ := h.ode
  have he := tests.energy hrt
  let Q := scaleAccel (x t) (d t) d' + 4 * μ + A t ^ 2 - α t ^ 2
  have ha : HasDerivAt A (Q - 2 * tan (x t) * d t * A t) t := by
    refine ((((tan_deriv hc.ne').comp t h.dx).mul hd).add
      (hb.const_mul (4 * μ))).congr_deriv ?_
    simp only [Function.comp_apply, Q, scaleAccel, A, α]
    ring
  have hv : m * u t < (e t * Q - A t * f) / (e t ^ 2 + A t ^ 2) :=
    (lt_div_iff₀ (by positivity)).mpr (tests.upper hrt hα)
  refine ⟨_, _, _, hψ, (angle_deriv ha he' he).congr_deriv ?_, h.dt.const_mul m,
    fun hw => (div_pos_iff_of_pos_right he).mp (arctan_pos.mp hw), ?_,
    (mul_pos hm h.speed).trans hv, hv⟩
  · ring
  · intro hzero
    change arctan (A t / e t) = 0
    rw [hzero, zero_div, arctan_zero]

lemma upper (hm : 0 < m) (hμ : 0 ≤ μ) (ht : ∀ᶠ t in 𝓝[<] b, Step m μ x T d u e t)
    (hl : Tendsto T (𝓝[<] b) atTop) :
    ∀ᶠ t in 𝓝[<] b, x t / m ≤ 3.09 := by
  let Y (s : ℝ) := -log (cos s)
  have sub : Ioo 0 (π / 2) ⊆ Icc (0 : ℝ) π :=
    fun _ h => ⟨h.1.le, h.2.le.trans (by linarith only [pi_pos])⟩
  have hY : StrictMonoOn Y (Ioo 0 (π / 2)) :=
    fun _ hs _ ht' hlt => neg_lt_neg (log_lt_log (cos_pos ht')
      (strictAntiOn_cos (sub hs) (sub ht') hlt))
  by_cases hr : 3.09 * m < π / 2
  swap
  · filter_upwards [ht] with t h
    exact (div_le_iff₀ hm).mpr (h.loc.2.le.trans (not_lt.mp hr))
  have h09 : 3.09 * m ∈ Ioo 0 (π / 2) := ⟨by positivity, hr⟩
  have hlt : 3.04 * m < 3.09 * m := by linarith only [hm]
  have h04 : 3.04 * m ∈ Ioo 0 (π / 2) := ⟨by positivity, hlt.trans hr⟩
  let L := Y (3.09 * m)
  have hc : Tendsto (fun t => 2 * μ * (t - b) ^ 2) (𝓝[<] b) (𝓝 0) := by
    have hb : Tendsto id (𝓝[<] b) (𝓝 b) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((hb.sub_const b).pow 2).const_mul (2 * μ)
  have hgap : 0 < L - Y (3.04 * m) := sub_pos.mpr (hY h04 h09 hlt)
  have hturn : ∀ᶠ t in 𝓝[<] b, Turns
      (fun s => Y (x s) + 2 * μ * (s - b) ^ 2 - L)
      (fun s => arctan ((tan (x s) * d s + 4 * μ * (s - b)) / e s))
      (fun s => m * T s) t := by
    filter_upwards [ht, hc.eventually (gt_mem_nhds hgap),
      hc.eventually (gt_mem_nhds (show 0 < m ^ 2 / 8 by positivity))] with t h hc₁ hc₂
    refine upper_step hm L t h ?_ fun hpos => ?_
    · linarith only [mul_le_mul_of_nonneg_right hc₂.le hμ]
    exact (lt_div_iff₀ hm).mpr ((hY.lt_iff_lt h04 h.loc).mp (by dsimp [Y] at *; linarith))
  filter_upwards [ht, eventually_nonpos hturn (hl.const_mul_atTop hm)
    (Or.inr ⟨π / 2, Eventually.of_forall (fun _ => (arctan_lt_pi_div_two _).le)⟩)] with t h hy
  exact (div_le_iff₀ hm).mpr ((hY.le_iff_le h.loc h09).mp
    ((le_add_of_nonneg_right (by positivity)).trans (sub_nonpos.mp hy)))

end

/-! ## Geodesic application -/

@[expose] public section

abbrev phys (h : Rep) : Rep := Canvas.phys 1 h

def τ (v : V 4) : ℝ := -v 0

def vertical : V 4 := tx 1 0

def pole (p : V 4) : V 3 := dir (sp p)

def drift (n : V 3) (v : V 4) : ℝ := n ⬝ᵥ sp v

def screen (n : V 3) (v w : V 4) : ℝ :=
  sp v ⬝ᵥ sp w - drift n v * drift n w

def accel (g : Rep) (p v : V 4) : V 4 := -Coord.christApply g p v v

def second (p v a : V 4) : ℝ :=
  screen (pole p) v v / χ p + drift (pole p) a

def energy (h : Rep) (p v : V 4) : ℝ := bil (h p) vertical v

def forcing (h : Rep) (p v : V 4) : ℝ :=
  bil (fderiv ℝ h p vertical) v v / 2

/-- Tests at a point, for a physical tangent vector. -/
def Pass (m : ℝ) (h : Rep) (p v : V 4) : Prop :=
  let g := phys h
  let a := accel g p v
  Tests m (-bil (g p) v v) (χ p) (drift (pole p) v)
    (second p v a) (τ v) (τ a) (energy h p v) (forcing h p v)

lemma continuous_χ : Continuous χ :=
  continuous_rad.comp (spCLM 3).continuous

lemma fderiv_χ {p : V 4} (hp : 0 < χ p) (v : V 4) :
    fderiv ℝ χ p v = drift (pole p) v := by
  have hne := rad_pos_iff.mp hp
  change fderiv ℝ (rad ∘ sp) p v = _
  rw [((differentiableAt_rad hne).hasFDerivAt.comp p (spCLM 3).hasFDerivAt).fderiv]
  exact fderiv_rad hne (sp v)

lemma cd_χ {p : V 4} (hp : 0 < χ p) : ContDiffAt ℝ ∞ χ p :=
  (contDiffAt_rad (rad_pos_iff.mp hp)).comp p (spCLM 3).contDiff.contDiffAt

lemma deriv_dot {n : ℕ} {x y : ℝ → V n} {x' y' : V n} {t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => x s ⬝ᵥ y s) (x' ⬝ᵥ y t + x t ⬝ᵥ y') t := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp hx i).mul (hasDerivAt_pi.mp hy i)

lemma deriv_mv {n : ℕ} {g : ℝ → Mat n n} {g' : Mat n n} {y : ℝ → V n} {y' : V n}
    {t : ℝ} (hg : HasDerivAt g g' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => g s *ᵥ y s) (g' *ᵥ y t + g t *ᵥ y') t :=
  hasDerivAt_pi.mpr fun i => deriv_dot (hasDerivAt_pi.mp hg i) hy

lemma deriv_bil {n : ℕ} {g : ℝ → Mat n n} {g' : Mat n n}
    {x y : ℝ → V n} {x' y' : V n} {t : ℝ}
    (hg : HasDerivAt g g' t) (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => bil (g s) (x s) (y s))
      (bil (g t) x' (y t) + (bil g' (x t) (y t) + bil (g t) (x t) y')) t := by
  unfold bil
  rw [← dotProduct_add]
  exact deriv_dot hx (deriv_mv hg hy)

lemma deriv_τ {x : ℝ → V 4} {v : V 4} {t : ℝ} (hx : HasDerivAt x v t) :
    HasDerivAt (fun s => τ (x s)) (τ v) t :=
  (hasDerivAt_pi.mp hx 0).neg

lemma deriv_sp {x : ℝ → V 4} {v : V 4} {t : ℝ} (hx : HasDerivAt x v t) :
    HasDerivAt (fun s => sp (x s)) (sp v) t :=
  (spCLM 3).hasFDerivAt.comp_hasDerivAt t hx

lemma deriv_χ {x : ℝ → V 4} {v : V 4} {t : ℝ}
    (hx : HasDerivAt x v t) (hp : 0 < χ (x t)) :
    HasDerivAt (fun s => χ (x s)) (drift (pole (x t)) v) t := by
  rw [← fderiv_χ hp]
  exact ((cd_χ hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hx

lemma deriv_drift {x v : ℝ → V 4} {u a : V 4} {t : ℝ}
    (hx : HasDerivAt x u t) (hv : HasDerivAt v a t) (hp : 0 < χ (x t)) :
    HasDerivAt (fun s => drift (pole (x s)) (v s))
      (screen (pole (x t)) u (v t) / χ (x t) + drift (pole (x t)) a) t := by
  have hne := rad_pos_iff.mp hp
  refine (deriv_dot ((differentiableAt_dir hne).hasFDerivAt.comp_hasDerivAt t (deriv_sp hx))
    (deriv_sp hv)).congr_deriv ?_
  rw [fderiv_dir hne, smul_dotProduct, sub_dotProduct, smul_dotProduct]
  simp only [Function.comp_apply, screen, drift, pole, χ, smul_eq_mul]
  ring

lemma phys_eq (h : Rep) (p : V 4) : phys h p = (cos (χ p) ^ 2)⁻¹ • h p := by
  simp only [phys, Canvas.phys, Canvas.factor, one_mul, χ]

lemma metric_of_solution {p : V 4} {h : Rep} (hs : Canvas.Solution 1 ∞ h p) :
    Coord.IsMetricAt ∞ h p :=
  ⟨hs.cd, hs.near_sliced.mono (fun _ hs' => hs'.isSymm), hs.sliced.det_ne⟩

lemma phys_reg [Canvas.API] {p : V 4} {h : Rep} (hs : Canvas.Solution 1 ∞ h p)
    (hp : χ p < π / 2) :
    Coord.IsMetricAt ∞ (phys h) p ∧ Sliced (phys h p) := by
  have hp' : 1 * rad (sp p) < π / 2 := (one_mul _).trans_lt hp
  obtain ⟨hd, hs'⟩ := Canvas.API.phys_regular hs.toBasic hp'
  refine ⟨⟨hd, ?_, hs'.det_ne⟩, hs'⟩
  filter_upwards [hs.near_sliced] with q hq
  rw [phys_eq]
  exact hq.isSymm.smul _

lemma compact_eq {p : V 4} (h : Rep) (hp : χ p ∈ Ioo 0 (π / 2)) :
    h p = cos (χ p) ^ 2 • phys h p := by
  rw [phys_eq, smul_inv_smul₀ (pow_ne_zero 2 (cos_pos hp).ne')]

lemma compact_deriv [Canvas.API] {p : V 4} {h : Rep}
    (hs : Canvas.Solution 1 ∞ h p) (hp : χ p ∈ Ioo 0 (π / 2)) (v : V 4) :
    fderiv ℝ h p v = cos (χ p) ^ 2 • fderiv ℝ (phys h) p v +
      (2 * cos (χ p) * (-sin (χ p) * drift (pole p) v)) • phys h p := by
  have he : h =ᶠ[𝓝 p] (fun q => cos (χ q) ^ 2 • phys h q) :=
    (continuous_χ.continuousAt.eventually (isOpen_Ioo.mem_nhds hp)).mono
      fun _ hq => compact_eq _ hq
  rw [he.fderiv_eq]
  have hx := (cd_χ hp.1).differentiableAt (by simp)
  have hg := (phys_reg hs hp.2).1.contDiffAt.differentiableAt (by simp)
  rw [← fderiv_χ hp.1]
  erw [fderiv_fun_smul (c := fun q => cos (χ q)^2) _ hg, fderiv_fun_pow 2 hx.cos, fderiv_cos hx]
  · norm_num only [nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rfl
  · exact hx.cos.pow 2

lemma forcing_eq [Canvas.API] {p : V 4} {h : Rep}
    (hs : Canvas.Solution 1 ∞ h p) (hp : χ p ∈ Ioo 0 (π / 2)) (v : V 4) :
    forcing h p v = cos (χ p) ^ 2 * forcing (phys h) p v := by
  have hd : drift (pole p) vertical = 0 := by simp [drift, vertical]
  rw [forcing, compact_deriv hs hp, hd, mul_zero, mul_zero, zero_smul, add_zero, smul_bil,
    forcing, mul_div_assoc]

end

lemma energy_deriv [Canvas.API] [CurvatureAPI] {p v : ℝ → V 4} {t : ℝ} {h : Rep}
    (hs : Canvas.Solution 1 ∞ h (p t)) (hl : χ (p t) ∈ Ioo 0 (π / 2))
    (hp : HasDerivAt p (v t) t)
    (hv : HasDerivAt v (accel (phys h) (p t) (v t)) t) :
    HasDerivAt (fun s => energy h (p s) (v s))
      (forcing h (p t) (v t) -
        2 * tan (χ (p t)) * drift (pole (p t)) (v t) * energy h (p t) (v t)) t := by
  refine (deriv_bil ((hs.cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hp)
    (hasDerivAt_const _ vertical) hv).congr_deriv ?_
  have hg : Coord.IsMetricAt 1 (phys h) (p t) := (phys_reg hs hl.2).1.of_le (by simp)
  erw [bil_zero_left, zero_add, forcing_eq hs hl, forcing, energy, Function.comp_apply,
    compact_deriv hs hl, compact_eq h hl]
  simp only [add_bil, smul_bil, accel, bil_neg_right, hg.bil_christApply, tan_eq_sin_div_cos]
  have hc := cos_pos hl
  field_simp
  ring

public lemma phys_cone [Canvas.API] (h : Rep) {p : V 4} (hp : χ p < π / 2) :
    (physical h).cone p = (Cone.ofSlice (phys h p)).reverse := by
  change ((Canvas.wall 1 h).g.cone p).reverse = _
  rw [Canvas.API.wall_phys _ one_pos ((one_mul _).trans_lt hp), one_pow, one_smul]

public lemma ceiling [Canvas.API] [CurvatureAPI] [Lor.GeoAPI] {m c : ℝ} {h : Rep}
    (hm : 0 < m) (hc : 0 < c)
    {U : Set (V 4)} (ho : IsOpen U)
    (hsub : χ ⁻¹' Ico c (π / 2) ⊆ U)
    (hs : ∀ p ∈ U, Canvas.Solution 1 ∞ h p)
    (hp : ∀ p v, χ p ∈ Ico c (π / 2) → 0 < τ v → bil (phys h p) v v ≤ 0 →
      Pass m h p v)
    (hn : Photon.NoCapture (phys h) {p | |χ p / m - 3| ≤ 0.09} τ)
    {a b : ℝ} {γ : ℝ → Tangent (flat 4)} (hab : a < b)
    (hg : (physical h).GeoOn γ (Ioo a b))
    (hca : ∀ t ∈ Ioo a b, (physical h).IsCausal (γ t))
    (hl : ∀ t ∈ Ioo a b, χ (γ t).base ∈ Ico c (π / 2)) :
    ∃ L : ℝ, ∀ t ∈ Ioo a b, L ≤ (γ t).base 0 := by
  by_contra! hx
  let p : ℝ → V 4 := fun t => (γ t).base
  let v (t : ℝ) := (γ t).vec
  let g := Lor.ofSlice (phys h)
  have hreg : g.Regular 2 U :=
    (Canvas.API.einstein ho hs).toRegular.of_le (by decide)
  have hU : MapsTo (fun t => (γ t).base) (Ioo a b) U :=
    fun t ht => hsub (hl t ht)
  have hgeo : g.GeoOn γ (Ioo a b) := hg.congr_metric fun t ht => by
    filter_upwards [continuous_χ.continuousAt.eventually (gt_mem_nhds (hl t ht).2)] with q hq
    have he := congrArg Cone.g (phys_cone h hq)
    exact he
  have hv {t} (ht : t ∈ Ioo a b) : v t ≠ 0 := by
    intro hzero
    obtain ⟨s, hs', hlt⟩ := hx (p t 0)
    have he := hgeo.flow_sub hreg hU (ordConnected_Ioo.uIcc_subset ht hs')
    have he' : γ t = ⟨p t, 0⟩ := by rw [← hzero]
    rw [he', hreg.flow_zero_vec (hU ht)] at he
    rw [← he] at hlt
    exact lt_irrefl _ hlt
  have hspeed {t} (ht : t ∈ Ioo a b) :
      0 < τ (v t) ∧ bil (phys h (p t)) (v t) (v t) ≤ 0 := by
    have hk : ((physical h).cone (p t)).causal (v t) := hca t ht
    rw [phys_cone h (hl t ht).2] at hk
    have hsli := (phys_reg (hs _ (hU ht)) (hl t ht).2).2
    exact ⟨hsli.causal_pos ((Cone.reverse_causal _ _).mp hk) (neg_ne_zero.mpr (hv ht)), hk.1⟩
  obtain ⟨s, hs'⟩ := nonempty_Ioo.mpr hab
  let μ := -g.normSq (γ s)
  have hμ : 0 ≤ μ := neg_nonneg.mpr (hspeed hs').2
  have hnorm {t} (ht : t ∈ Ioo a b) : bil (phys h (p t)) (v t) (v t) = -μ :=
    (hgeo.normSq hreg hU (ordConnected_Ioo.uIcc_subset hs' ht)).trans (neg_neg _).symm
  have hd {t} (ht : t ∈ Ioo a b) :
      HasDerivAt p (v t) t ∧ HasDerivAt v (accel (phys h) (p t) (v t)) t :=
    ((g.geoOn_flat_iff).mp hgeo t ht).imp
      (fun h' => h'.hasDerivAt (isOpen_Ioo.mem_nhds ht))
      (fun h' => h'.hasDerivAt (isOpen_Ioo.mem_nhds ht))
  have htend : Tendsto (fun t => τ (p t)) (𝓝[<] b) atTop := by
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨r, hr, hlt⟩ := hx (-M)
    filter_upwards [Ioo_mem_nhdsLT hr.2] with t ht
    have hM : M < τ (p r) := by simpa [τ, p] using neg_lt_neg hlt
    refine (hM.trans (rises (f := fun t => τ (p t)) ht.1 fun z hz => ?_)).le
    have hz' := ordConnected_Ioo.out hr (show t ∈ Ioo a b from ⟨hr.1.trans ht.1, ht.2⟩) hz
    exact ⟨_, deriv_τ (hd hz').1, fun _ => (hspeed hz').1⟩

  have hstep : ∀ᶠ t in 𝓝[<] b, Step m μ (fun t => χ (p t)) (fun t => τ (p t))
      (fun t => drift (pole (p t)) (v t)) (fun t => τ (v t))
      (fun t => energy h (p t) (v t)) t := by
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    have hχ : χ (p t) ∈ Ioo 0 (π / 2) := ⟨hc.trans_le (hl t ht).1, (hl t ht).2⟩
    obtain ⟨hd₁, hd₂⟩ := hd ht
    refine ⟨hχ, (hspeed ht).1, deriv_χ hd₁ hχ.1, deriv_τ hd₁, _, _, _,
      deriv_drift hd₁ hd₂ hχ.1, deriv_τ hd₂, energy_deriv (hs _ (hU ht)) hχ hd₁ hd₂, ?_⟩
    rw [show μ = -bil (phys h (p t)) (v t) (v t) by rw [hnorm ht, neg_neg]]
    exact hp _ _ (hl t ht) (hspeed ht).1 (hspeed ht).2
  obtain ⟨l, hlt, hring⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    ((lower hm hstep htend).and ((upper hm hμ hstep htend).and (Ioo_mem_nhdsLT hab)))
  refine hn l b hlt p v μ hμ (fun t ht' => ?_) htend
  obtain ⟨hlow, hhigh, ht⟩ := hring ht'
  refine ⟨show |χ (p t) / m - 3| ≤ 0.09 from abs_le.mpr ⟨?_, ?_⟩, hv ht, hnorm ht, hd ht⟩ <;>
    linarith only [hlow, hhigh]

/-! ## Sphere curvature and pointwise trapping -/

@[expose] public section

def radial (n : V 3) : V 4 := tx 0 n

/-- Second form of a round sphere, multiplied by radius.
Used on angular vectors and with normal `ν`. -/
def expansion (g : Rep) (p ν v : V 4) : ℝ :=
  screen (pole p) v v * bil (g p) ν (radial (pole p)) + χ p * bil (g p) ν (accel g p v)

def Angular (p v : V 4) : Prop := v 0 = 0 ∧ drift (pole p) v = 0

def Traps (g : Rep) (p ν : V 4) : Prop :=
  drift (pole p) ν < 0 ∧ ∀ v, Angular p v → v ≠ 0 → expansion g p ν v < 0

end

lemma trace_neg {A B : Mat 2 2} (h : A.PosDef) (hb : ∀ v ≠ 0, bil B v v < 0) :
    (A * B).trace < 0 := by
  have h0 : 0 < A 0 0 := h.diag_pos
  let v : V 2 := ![A 0 0, A 1 0]
  let w : V 2 := ![-A 1 0, A 0 0]
  have hn : v ≠ 0 := fun he => h0.ne' (congrFun he 0)
  let y : V 2 := ![0, 1]
  have he : A 0 0 ^ 2 * (A * B).trace =
      A 0 0 * bil B v v + bil A w w * bil B y y := by
    simp [Matrix.trace, Matrix.mul_apply, bil, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      v, w, y, h.isSymm.apply 1 0]
    ring
  by_contra! hx
  replace he := he ▸ mul_nonneg (sq_nonneg (A 0 0)) hx
  refine he.not_gt (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h0 (hb v hn))
    (mul_nonpos_of_nonneg_of_nonpos (h.bil_nonneg w) (hb y ?_).le))
  exact fun he' => one_ne_zero (congrFun he' 1)

def slice (r s : ℝ) (z : V 3) : V 4 := tx s (r • z)

lemma cd_slice (r s : ℝ) (k : ℕ∞ω) : Cd (flat 3) (flat 4) k (slice r s) :=
  cd_flat_iff.mpr ((txCLE 3).contDiff.comp
    ((contDiff_const (c := s)).prodMk ((contDiff_const (c := r)).smul contDiff_id)))

lemma slice_jac (r s : ℝ) (z v : V 3) :
    jac (flat 3) (flat 4) (slice r s) z *ᵥ v = tx 0 (r • v) := by
  have h := (txCLE 3).hasFDerivAt.comp z
    ((hasFDerivAt_const s z).prodMk ((hasFDerivAt_id z).const_smul r))
  rw [jac_flat_mulVec]
  exact DFunLike.congr_fun h.fderiv v

abbrev J (r s : ℝ) := jac (sph 2) (flat 4) (roundSphere r s)

lemma J_mul (r s : ℝ) (z : sph 2) (v : V 2) :
    J r s z *ᵥ v = tx 0 (r • (sph.frame z *ᵥ v)) := by
  change jac (sph 2) (flat 4) (slice r s ∘ sph.incl) z *ᵥ v = _
  rw [jac_comp z (cd_slice r s 1 _) (sph.cd_incl 1 _), ← Matrix.mulVec_mulVec, slice_jac]
  rfl

lemma sphere_geo {r : ℝ} (hr : 0 < r) (s : ℝ) (z : sph 2) :
    χ (roundSphere r s z) = r ∧ pole (roundSphere r s z) = sph.incl z := by
  have hz := rad_eq_one.mpr z.property
  simp [χ, roundSphere, pole, rad_smul, abs_of_pos hr, hz, dir_smul hr, dir_eq hz, sph.incl]

lemma J_ang {r : ℝ} (hr : 0 < r) (s : ℝ) (z : sph 2) {v : V 2} (hv : v ≠ 0) :
    Angular (roundSphere r s z) (J r s z *ᵥ v) ∧ J r s z *ᵥ v ≠ 0 := by
  rw [J_mul]
  refine ⟨⟨rfl, ?_⟩, fun he => hv (sph.frame_injective z ?_)⟩
  · rw [(sphere_geo hr s z).2, drift, sp_tx, dotProduct_smul, sph.dot_frame, smul_zero]
  · apply_fun sp at he
    rw [sp_tx, sp_zero, smul_eq_zero] at he
    rw [he.resolve_left hr.ne', Matrix.mulVec_zero]

lemma J_range {r : ℝ} (hr : 0 < r) {s : ℝ} {z : sph 2} {v : V 4}
    (ha : Angular (roundSphere r s z) v) : ∃ w, J r s z *ᵥ w = v := by
  obtain ⟨ht, hd⟩ := ha
  rw [drift, (sphere_geo hr s z).2] at hd
  obtain ⟨w, hw⟩ := (sph.mem_range_frame z _).mpr hd
  exact ⟨r⁻¹ • w, by
    rw [J_mul, Matrix.mulVec_smul, smul_inv_smul₀ hr.ne', hw, ← ht, tx_sp]⟩

lemma angular_orth {r : ℝ} (hr : 0 < r) {s : ℝ} {z : sph 2} {v ν : V 4} {G : Mat 4 4}
    (hg : G.IsSymm) (hn : (J r s z)ᵀ *ᵥ G *ᵥ ν = 0)
    (ha : Angular (roundSphere r s z) v) : bil G ν v = 0 := by
  obtain ⟨w, rfl⟩ := J_range hr ha
  rw [hg.bil_comm, bil, dotProduct_comm, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hn, zero_dotProduct]

public lemma pole_unit {p : V 4} (hp : 0 < χ p) : pole p ⬝ᵥ pole p = 1 :=
  rad_eq_one.mp (rad_dir (rad_pos_iff.mp hp))

lemma sphere_curve {p v : ℝ → V 4} {r t : ℝ} {a : V 4}
    (hr : 0 < r) (hχ : ∀ s, χ (p s) = r) (ht : ∀ s, τ (p s) = τ (p t))
    (hp : ∀ s, HasDerivAt p (v s) s) (hv : HasDerivAt v a t) :
    Angular (p t) (a + (screen (pole (p t)) (v t) (v t) / r) • radial (pole (p t))) := by
  have hpos (s : ℝ) : 0 < χ (p s) := hχ s ▸ hr
  have hd (s : ℝ) : drift (pole (p s)) (v s) = 0 := by
    have h := deriv_χ (hp s) (hpos s)
    rw [funext hχ] at h
    exact h.unique (hasDerivAt_const ..)
  have hz (s : ℝ) : τ (v s) = 0 := by
    have h := deriv_τ (hp s)
    rw [funext ht] at h
    exact h.unique (hasDerivAt_const ..)
  constructor
  · have h := deriv_τ hv
    rw [funext hz] at h
    simpa [τ, radial] using h.unique (hasDerivAt_const ..)
  · have h := deriv_drift (hp t) hv (hpos t)
    rw [funext hd, hχ] at h
    rw [drift, sp_add, sp_smul, radial, sp_tx, dotProduct_add, dotProduct_smul,
      pole_unit (hpos t), smul_eq_mul, mul_one, add_comm]
    exact h.unique (hasDerivAt_const ..)

lemma sphere_hessian {r : ℝ} (hr : 0 < r) {F : V 2 → V 4} (hf : ContDiff ℝ 2 F)
    (hχ : ∀ z, χ (F z) = r) (ht : ∀ z y, τ (F z) = τ (F y))
    (z u : V 2) :
    let v := fderiv ℝ F z u
    Angular (F z) (fderiv ℝ (fderiv ℝ F) z u u +
      (screen (pole (F z)) v v / r) • radial (pole (F z))) := by
  let x (t : ℝ) := z + t • u
  have hx (t : ℝ) : HasDerivAt x u t := by
    simpa [x] using (((hasDerivAt_id' t).smul_const u).const_add z)
  rw [← show x 0 = z by simp [x]]
  refine sphere_curve (p := F ∘ x) (v := fun t => fderiv ℝ F (x t) u) hr
    (fun _ => hχ _) (fun _ => ht _ _)
    (fun t => (hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t (hx t)) ?_
  have hd := (hf.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  simpa using ((hd _).hasFDerivAt.comp_hasDerivAt 0 (hx 0)).clm_apply (hasDerivAt_const 0 u)

lemma sphere_second [Canvas.API] [SecondAPI] {r s : ℝ} (hr : 0 < r) (hlt : r < π / 2)
    (z : sph 2) (h : Rep) (ν : V 4) (hs : (phys h (roundSphere r s z)).IsSymm)
    (hn : (J r s z)ᵀ *ᵥ phys h (roundSphere r s z) *ᵥ ν = 0) (u : V 2) :
    r * bil ((physical h).second (sph 2) (roundSphere r s) z ν) u u =
      expansion (phys h) (roundSphere r s z) ν (J r s z *ᵥ u) := by
  let p := roundSphere r s z
  let y := (sph 2).chart z z
  let F : V 2 → V 4 := roundSphere r s ∘ ((sph 2).chart z).symm
  have hf : ContDiff ℝ 2 F :=
    (cd_flat_iff.mp (cd_slice r s 2)).comp (sph.contDiff_param (sph.side z) 2)
  have hy : F y = p :=
    congrArg (roundSphere r s) (((sph 2).chart z).left_inv ((sph 2).mem z))
  have hχ : χ p = r := (sphere_geo hr s z).1
  have he : (show Rep from (physical h).mat) =ᶠ[𝓝 (F y)] phys h := by
    rw [hy]
    filter_upwards [continuous_χ.continuousAt.eventually (gt_mem_nhds (hχ.trans_lt hlt))]
      with q hq
    have he' := congrArg Cone.g (phys_cone h hq)
    exact he'
  rw [Lor.second, Mfd.inChart_flat]
  change r * bil (Coord.second (physical h).mat F y ν) u u =
    expansion (phys h) p ν (jacmat F y *ᵥ u)
  rw [Coord.second_congr he (EventuallyEq.refl _ F), Coord.bil_second _ hf.contDiffAt, hy,
    jacmat_mulVec, expansion, hχ, accel, bil_add_right, bil_neg_right]
  have ha := sphere_hessian hr hf (fun _ => (sphere_geo hr s _).1) (fun _ _ => rfl) y u
  dsimp only at ha
  rw [hy] at ha
  change (phys h p).IsSymm at hs
  have hb := angular_orth hr hs hn ha
  rw [bil_add_right, bil_smul_right] at hb
  field_simp at hb
  linarith only [hb]

lemma sphere_trapped [Canvas.API] [SecondAPI] {r : ℝ} (hr : 0 < r) (hlt : r < π / 2)
    (s : ℝ) {h : Rep} (hs : ∀ p, χ p = r → Canvas.Solution 1 ∞ h p)
    (ht : ∀ p, χ p = r → ∀ ν, 0 < τ ν → bil (phys h p) ν ν ≤ 0 → Traps (phys h) p ν) :
    TrappedSphere (physical h) (roundSphere r s) := by
  have hχ (z) := (sphere_geo hr s z).1
  have hc (z) := phys_cone h ((hχ z).trans_lt hlt)
  have hg (z) := (phys_reg (hs _ (hχ z)) ((hχ z).trans_lt hlt)).2
  have hval (z) : (physical h).mat (roundSphere r s z) = phys h (roundSphere r s z) := by
    have hv := congrArg Cone.g (hc z)
    exact hv
  have hpos (z) : ((physical h).first (sph 2) (roundSphere r s) z).PosDef := by
    change (pull ((physical h).mat (roundSphere r s z)) (J r s z)).PosDef
    rw [hval]
    refine posDef_iff_bil.mpr ⟨(hg z).isSymm.pull _, fun v hv => ?_⟩
    rw [bil_pull]
    obtain ⟨ha, hn⟩ := J_ang hr s z hv
    exact (hg z).bil_pos ha.1 hn
  refine ⟨(cd_slice r s ∞).comp (sph.cd_incl ∞), ?_, hpos, ?_⟩
  · intro z y he
    apply_fun sp at he
    simp only [roundSphere, sp_tx] at he
    exact Subtype.ext (smul_right_injective _ hr.ne' he)
  · intro z ν hn hν hca
    rw [hval] at hn
    rw [Lor.causal, hc] at hca
    have htime : 0 < τ ν :=
      (hg z).causal_pos ((Cone.reverse_causal _ _).mp hca) (neg_ne_zero.mpr hν)
    have htrap := ht _ (hχ z) ν htime hca.1
    refine trace_neg (hpos z).inv (fun u hu => ?_)
    obtain ⟨ha, hne⟩ := J_ang hr s z hu
    apply (mul_lt_mul_iff_right₀ hr).mp
    rw [mul_zero, sphere_second hr hlt _ _ _ (hg z).isSymm hn]
    exact htrap.2 _ ha hne

lemma barrier {h : Rep} {p : V 4} (hp : χ p ∈ Ioo 0 (π / 2))
    (hs : Canvas.Solution 1 ∞ h p)
    (ht : ∀ ν, 0 < τ ν → bil (phys h p) ν ν ≤ 0 → Traps (phys h) p ν) :
    (compact h).TemporalAt (-χ) p := by
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr ((cd_χ hp.1).neg.of_le (by simp)), fun v hv hn => ?_⟩
  rw [jac_mulVec, linChart_line, linChart_symm_flat]
  change 0 < fderiv ℝ (-χ) p v
  rw [fderiv_neg, neg_apply, fderiv_χ hp.1]
  have hu : 0 < τ v :=
    hs.sliced.causal_pos ((Cone.reverse_causal _ _).mp hv) (neg_ne_zero.mpr hn)
  refine neg_pos.mpr (ht v hu ?_).1
  rw [phys_eq, smul_bil]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hv.1

/-! ## Normalization -/

lemma accel_smul (g : Rep) (p v : V 4) (b : ℝ) :
    accel g p (b • v) = b ^ 2 • accel g p v := by
  rw [accel, accel, smul_neg]
  congr 1
  funext i
  simp only [Coord.christApply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma τ_smul (v : V 4) (b : ℝ) : τ (b • v) = b * τ v := by
  simp [τ]

lemma drift_smul (n : V 3) (v : V 4) (b : ℝ) :
    drift n (b • v) = b * drift n v := by
  rw [drift, sp_smul, dotProduct_smul]
  rfl

lemma screen_smul (n : V 3) (v : V 4) (b : ℝ) :
    screen n (b • v) (b • v) = b ^ 2 * screen n v v := by
  rw [screen, screen, sp_smul, smul_dotProduct, dotProduct_smul, drift_smul,
    smul_eq_mul, smul_eq_mul]
  ring

lemma expansion_smul (g : Rep) (p ν v : V 4) (a b : ℝ) :
    expansion g p (a • ν) (b • v) = (a * b ^ 2) * expansion g p ν v := by
  rw [expansion, expansion, screen_smul, accel_smul, bil_smul_left, bil_smul_left, bil_smul_right]
  ring

lemma Tests.smul {m μ x d d' u u' e f : ℝ} (h : Tests m μ x d d' u u' e f)
    {a : ℝ} (ha : 0 < a) :
    Tests m (a ^ 2 * μ) x (a * d) (a ^ 2 * d') (a * u) (a ^ 2 * u') (a * e) (a ^ 2 * f) where
  lower hl := by
    linear_combination a ^ 2 * h.lower hl
  energy hh := mul_pos ha (h.energy hh)
  upper hh := by
    intro α hα
    obtain ⟨β, rfl⟩ : ∃ β, α = a * β := ⟨α / a, (mul_div_cancel₀ _ ha.ne').symm⟩
    have hβ : β ^ 2 ≤ m ^ 2 * μ := by
      rw [mul_pow, mul_left_comm (m ^ 2)] at hα
      exact (mul_le_mul_iff_right₀ (sq_pos_of_pos ha)).mp hα
    have hh' := h.upper hh hβ
    dsimp only [scaleAccel] at hh' ⊢
    linear_combination a ^ 3 * hh'

lemma Pass.smul {m : ℝ} {h : Rep} {p v : V 4} (hp : Pass m h p v)
    {a : ℝ} (ha : 0 < a) : Pass m h p (a • v) := by
  dsimp only [Pass, second, energy, forcing] at hp ⊢
  rw [accel_smul, τ_smul, τ_smul, screen_smul, drift_smul, drift_smul, bil_smul_smul,
    bil_smul_right, bil_smul_smul, ← mul_neg, mul_div_assoc, ← mul_add, mul_div_assoc]
  exact hp.smul ha

@[expose] public section

variable [Request] [Design] [Moment]

/-- Pointwise tests, to be verified for causal vectors `v` of norm 1. -/
structure Checks (δ : ℝ) (h : Rep) (p v : V 4) : Prop where
  pass : Pass m h p v
  drift : χ p ≤ high δ → drift (pole p) v < 0
  expansion : χ p ≤ high δ → ∀ w, Angular p w → ‖w‖ = 1 → expansion (phys h) p v w < 0

def Safe (δ : ℝ) (h : Rep) : Prop :=
  ∀ p v, χ p ∈ Ico (low δ) (π / 2) →
    ‖v‖ = 1 → 0 < τ v → bil (phys h p) v v ≤ 0 → Checks δ h p v

end

variable [Request] [Design] [Moment]

lemma Safe.check {δ : ℝ} {h : Rep} (hs : Safe δ h) {p v : V 4}
    (hp : χ p ∈ Ico (low δ) (π / 2)) (hv : 0 < τ v) (hc : bil (phys h p) v v ≤ 0) :
    Pass m h p v ∧ (χ p ≤ high δ → Traps (phys h) p v) := by
  have hn : v ≠ 0 := by rintro rfl; simp [τ] at hv
  let a := ‖v‖⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hnorm (w : V 4) (hw : w ≠ 0) : ‖‖w‖⁻¹ • w‖ = 1 := by
    simp [norm_smul, hw]
  have hck := hs p (a • v) hp (hnorm _ hn) (by rw [τ_smul]; positivity)
    (by rw [bil_smul_smul]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hc)
  refine ⟨?_, fun hl => ⟨?_, fun w hw hn' => ?_⟩⟩
  · exact inv_smul_smul₀ ha.ne' v ▸ hck.pass.smul (inv_pos.mpr ha)
  · apply (mul_lt_mul_iff_right₀ ha).mp
    rw [← drift_smul, mul_zero]
    exact hck.drift hl
  · apply (mul_lt_mul_iff_right₀ (show 0 < a * (‖w‖⁻¹)^2 by positivity)).mp
    rw [← expansion_smul, mul_zero]
    exact hck.expansion hl _ ⟨by simp [hw.1], by rw [drift_smul, hw.2, mul_zero]⟩ (hnorm w hn')

public theorem Safe.guard [Canvas.API] [CurvatureAPI] [Lor.GeoAPI] [SecondAPI]
    {δ : ℝ} {h : Rep} (hs : Safe δ h) (hδ : δ ∈ Ioc 0 0.01) (hm : m < 1 / 8)
    (hg : ∀ p ∈ Align.outerTube δ, Canvas.Solution 1 ∞ h p)
    (hn : Photon.NoCapture (phys h) {p | |χ p / m - 3| ≤ 0.09} τ) :
    Guard δ h := by
  obtain ⟨hpos, hle⟩ := hδ
  have hm0 : 0 < m := m_pos
  have hp : 0 < low δ := mul_pos hm0 (by linarith)
  have hout : m * (2 - 2 * δ) < low δ := (mul_lt_mul_iff_right₀ hm0).mpr (by linarith)
  have hl : low δ ≤ mid δ := (mul_le_mul_iff_right₀ hm0).mpr (by linarith)
  have hr : mid δ ≤ high δ := (mul_le_mul_iff_right₀ hm0).mpr (by linarith)
  have hlt : high δ < π / 2 := by unfold high; linarith [two_le_pi, mul_pos hm0 hpos]
  constructor
  · intro p hx
    have hlt' := hx.2.trans_lt hlt
    exact barrier ⟨hp.trans_le hx.1, hlt'⟩ (hg p ⟨hout.le.trans hx.1, hlt'.le⟩)
      fun _ hv hc => (hs.check ⟨hx.1, hlt'⟩ hv hc).2 hx.2
  · intro s
    have hlt' := hr.trans_lt hlt
    exact sphere_trapped (hp.trans_le hl) hlt' s
      (fun p hx => hg p ⟨(hout.le.trans hl).trans_eq hx.symm, hx.trans_le hlt'.le⟩)
      (fun p hx _ hv hc => (hs.check ⟨hl.trans_eq hx.symm, hx.trans_lt hlt'⟩ hv hc).2 (hx.trans_le hr))
  · intro a b γ
    exact ceiling hm0 (hp.trans_le (hl.trans hr))
      ((isOpen_Ioo (a := m * (2 - 2 * δ)) (b := π / 2)).preimage continuous_χ)
      (fun _ hx => ⟨hout.trans_le (hl.trans (hr.trans hx.1)), hx.2⟩)
      (fun p hx => hg p ⟨hx.1.le, hx.2.le⟩)
      (fun _ _ hx hv hc => (hs.check ⟨hl.trans (hr.trans hx.1), hx.2⟩ hv hc).1) hn

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Radial
