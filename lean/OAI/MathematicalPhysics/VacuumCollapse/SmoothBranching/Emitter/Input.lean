module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Slope.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.AvoidDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Ratio
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Station input for the singular chamber

All local to chamber I. `Good p s g` packages window convergence and tests
on the limiting station.

## How to read the hypotheses against the manuscript (not formalized)

For discussion here see Ih1 and Prop. Calibrated launch / Ai1 (A) or
Ic2 / Va3.1 (C).
Specifically:

* Use calendars differing from ours by a constant. Take a fixed seam phase at
  the limiting vacuum station in I, and a long positive integer multiple
  `P` of the period. Use
  `L n = exp(-τ + c(τ))` at seams (calendar time τ), times any fixed positive
  factor for the overall units. Then `c' → 0` gives `ratio`. `s.g` is the physical
  station field in units of the length at the first seam, including its exponential
  weight in time; in particular
  `s.g(t+P,x) = ρ² s.g(t,x)` where `ρ = exp(-P)`. That is, normalize by the seam
  scale **held constant** on the window.
* Take a closed spatial disk with rim in the outflow overlap, and a slightly larger
  one available. `conv`, the only metric hypothesis on actual launches here, uses
  order 2 on an open neighborhood of the compact window. Obtain this on fixed-length
  windows from tracking in low comparison (request ample spare orders), power-small
  drift derivatives, and ticket convergence with fixed periodic phase. Temporal
  slices throughout. Harmless to relabel space by a fixed smooth radial diffeomorphism.

* `trap`: see introduction of `Emitter.Avoid.Defs` (applies in both A and C).
* `freq`: `theta` gives affine-parameter derivative ratio seam-to-seam. For null
  rays this is comparable, with constants independent of the period multiple, to
  ρ² times the initial/final cylinder-coordinate photon frequency ratio (the metric at
  the second seam has length unit scaled by ρ). So it suffices to take a long enough
  multiple by Za4.1 and the compact-averaging argument of Ih1.2.
* Use for `s.z` the slope data at the seam of the stationary source (fixed return,
  null, internal). Here frequency gain is exactly exp(-κ P) per period by contact
  exponent κ (Za4). Thus `θ = exp(-(2-κ)P)`; this is <1 since κ is tiny, but
  strictly larger than ρ². Hence `d = 2-κ`.
* `Repeller`: Za4.2 source conditions give four distinct slow contact-space exponents
  αᵢκ and (1−αᵢ)κ, and contact quotient exponent κ, all positive. These give the
  return spectrum tangent to the null cone in slope states, since null slopes are
  smoothly equivalent to null cotangent directions. For the normal quotient use
  `b = -g(w,w)`, `w=(1,v)`, as defining function. Along a trajectory it changes by
  the squared affine-parameter derivative ratio; between successive seams when
  returning with fixed metric units, it thus changes by this factor divided by ρ².
  At red the derivative on the normal quotient therefore has multiplier θ²/ρ² (<1).
  This gives a stable eigenvector which we can normalize by `db`, and an expanding
  summand admitting an eigenbasis with strict sup-norm expansion. For the full
  derivative's ordinary norm bound `D_lt`, take e.g. R = exp(.01 P) and a long multiple
  (power of the short return derivative with spectral radius exp(κ P_short)).
  Then `slow` and `jac` hold with room.

As part of `EngineI` there is also a curvature test on the limiting ray (`Curvature.Defs`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Topology Set
open scoped Matrix.Norms.Elementwise
open Slope

/-- Data visible to the global theory. -/
structure Profile where
  /-- Closed spatial disk. -/
  D : Set (V 3)
  /-- Length of a period. We use a long period (multiple of a short one). -/
  P : ℝ
  /-- Distinguished seam point at the station. -/
  x : V 3
  /-- Decay exponent for remaining affine parameter. -/
  d : ℝ

/-- Seam times, in calendar coordinates. -/
def Profile.a (p : Profile) (n : ℕ) : ℝ :=
  n * p.P

/-- Length-scale ratio in the limit. -/
def Profile.ρ (p : Profile) : ℝ :=
  Real.exp (-p.P)

abbrev MatField := V 4 → Mat 4 4

/-- One-window station data, plus length scale. -/
structure Station (_p : Profile) where
  g : MatField
  L : ℕ → ℝ
  z : Z
  R : ℝ

namespace Station

variable {p : Profile} (s : Station p)

/-- Actual metric in seam coordinates, with length-scale normalization. -/
def window (g : MatField) (n : ℕ) : MatField :=
  Coord.window g (p.a n) (s.L n)

/-- Predicted seam-to-seam ratio of increments of affine parameter. -/
def θ : ℝ :=
  theta s.g 0 s.z p.P

def red (t : ℝ) : Z :=
  flow s.g 0 s.z t

def pos (t : ℝ) : V 4 :=
  Slope.pos t (s.red t)

def step (z : Z) : Z :=
  flow s.g 0 z p.P

/-- Return derivative splits as contracting (normal to the null cone)
plus expanding (tangent to it). We scale the first coordinate using the
defining function of the cone. -/
def Repeller : Prop :=
  ∃ (e : (ℝ × V 5) ≃L[ℝ] Z) (A : ℝ →L[ℝ] ℝ) (B : V 5 ≃L[ℝ] V 5),
    ‖A‖ < 1 ∧ ‖B.symm.toContinuousLinearMap‖ < 1 ∧
    (∀ w, fderiv ℝ s.step s.z (e w) = e (A w.1, B w.2)) ∧
    ∀ w, fderiv ℝ (b s.g 0) s.z (e w) = w.1

theorem red_zero : s.red 0 = s.z := flow_self _ _ _

end Station

/-- Calendar scales and convergence, and finite-window tests at the limiting
station. The explicit length-scale ratio `ρ` allows e.g. a drift-rate offset
from `p.ρ` (Paper VI). These inputs suffice to produce the two emitters
(given also a curvature test) and finite affine length to the tip.
For phase-measure results see `Good` below. -/
structure GoodBasic (p : Profile) (s : Station p) (g : MatField) (ρ : ℝ) : Prop where
  compact : IsCompact p.D
  period : 0 < p.P
  scale (n : ℕ) : 0 < s.L n
  ρ_pos : 0 < ρ
  ratio : Tendsto (fun n => s.L (n + 1) / s.L n) atTop (𝓝 ρ)
  conv : ∀ t ∈ uIcc 0 p.P, ∀ x ∈ p.D,
    Coord.TendsMetricAt 2 atTop (s.window g) s.g (tx t x)
  temporal : ∀ t ∈ uIcc 0 p.P, ∀ x ∈ p.D, SpacelikeTime (s.g (tx t x))
  freq : ∀ z, Stays s.g 0 z p.P p.D → b s.g 0 z = 0 → theta s.g 0 z p.P < 1 / 2
  -- The distinguished ray, red
  stay : Stays s.g 0 s.z p.P (interior p.D)
  pos : s.z.1 = p.x
  fixed : s.step s.z = s.z
  null : b s.g 0 s.z = 0
  hyperbolic : s.Repeller
  R_one : 1 < s.R
  D_lt : ‖fderiv ℝ s.step s.z‖ < s.R
  slow : ρ * s.R < 1
  d_eq : Real.log s.θ / p.P = -p.d
  blow : ρ ^ 2 < s.θ
  jac : ρ ^ 3 * s.R ^ 2 < s.θ

/-- In the original regime: length-scale ratio `p.ρ` and a trapping
hypothesis used for the phase-measure estimate. -/
structure Good (p : Profile) (s : Station p) (g : MatField) : Prop
    extends GoodBasic p s g p.ρ where
  trap : Trapping {z | Stays s.g 0 z p.P p.D ∧ b s.g 0 z = 0} s.step

namespace Profile

variable (p : Profile)

theorem a_succ (n : ℕ) : p.a (n + 1) = p.a n + p.P := by
  simp [a, add_mul]

theorem ρ_pos : 0 < p.ρ := Real.exp_pos _

end Profile

/-- Actual seam-to-seam slope map. -/
def Profile.step (p : Profile) (g : MatField) (n : ℕ) (z : Z) : Z :=
  flow g (p.a n) z (p.a (n + 1))

namespace GoodBasic

variable {p : Profile} {s : Station p} {g : MatField} {ρ : ℝ} (h : GoodBasic p s g ρ)
include h

theorem ratio_L : Ratio s.L ρ :=
  ⟨Eventually.of_forall h.scale, h.ρ_pos, h.ratio⟩

theorem ρ_lt : ρ < 1 :=
  (le_mul_of_one_le_right h.ρ_pos.le h.R_one.le).trans_lt h.slow

theorem θ_pos : 0 < s.θ :=
  lt_trans (pow_pos h.ρ_pos _) h.blow

theorem a_tendsto : Tendsto p.a atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const h.period

theorem stays : Stays s.g 0 s.z p.P p.D :=
  h.stay.mono interior_subset

theorem theta_lt : s.θ < 1 :=
  (h.freq s.z h.stays h.null).trans (by norm_num)

theorem d_pos : 0 < p.d := by
  rw [← neg_lt_zero, ← h.d_eq]
  exact div_neg_of_neg_of_pos (Real.log_neg h.θ_pos h.theta_lt) h.period

theorem a_strict : StrictMono p.a :=
  strictMono_nat_of_lt_succ fun n => by
    rw [p.a_succ]
    exact lt_add_of_pos_right _ h.period

theorem cover {n : ℕ} {t : ℝ} (hle : p.a n ≤ t) :
    ∃ m ≥ n, ∃ u ∈ uIcc 0 p.P, t = p.a m + u := by
  obtain ⟨m, hm⟩ :=
    ((eventually_ge_atTop n).and (h.a_tendsto.eventually (eventually_gt_atTop t))).exists
  by_contra! hf
  have : p.a m ≤ t := by
    have hmn : n ≤ m := hm.1
    clear hm
    induction m, hmn using Nat.le_induction with
    | base => exact hle
    | succ m hmn ih =>
      by_contra! hgt
      apply hf m hmn (t - p.a m) _ (add_sub_cancel _ _).symm
      rw [p.a_succ, add_comm] at hgt
      rw [uIcc_of_le h.period.le]
      exact ⟨sub_nonneg.mpr ih, sub_le_iff_le_add.mpr hgt.le⟩
  exact hm.2.not_ge this

theorem eventually {Q : ℝ → Prop} :
    (∀ᶠ t in atTop, Q t) ↔ ∀ᶠ n in atTop, ∀ u ∈ uIcc 0 p.P, Q (p.a n + u) := by
  constructor
  · rintro hQ
    obtain ⟨t, ht⟩ := eventually_atTop.mp hQ
    filter_upwards [h.a_tendsto.eventually (eventually_ge_atTop t)] with n hn u hu
    rw [uIcc_of_le h.period.le] at hu
    exact ht _ (hn.trans (le_add_of_nonneg_right hu.1))
  · intro hQ
    obtain ⟨n, hn⟩ := eventually_atTop.mp hQ
    filter_upwards [eventually_ge_atTop (p.a n)] with t ht
    obtain ⟨m, hm, u, hu, rfl⟩ := h.cover ht
    exact hn m hm u hu

/-- Compact-window criterion for convergence. -/
theorem tendsto {α : Type*} {f : ℝ → α} {l : Filter α}
    (hf : ∀ u ∈ uIcc 0 p.P, Tendsto (fun nu : ℕ × ℝ => f (p.a nu.1 + nu.2))
      (atTop ×ˢ 𝓝[uIcc 0 p.P] u) l) :
    Tendsto f atTop l := by
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  apply h.eventually.mpr
  have all : ∀ᶠ nu : ℕ × ℝ in atTop ×ˢ 𝓝ˢ (uIcc 0 p.P),
      nu.2 ∈ uIcc 0 p.P → f (p.a nu.1 + nu.2) ∈ s := by
    rw [isCompact_uIcc.prod_nhdsSet_eq_biSup]
    simp only [eventually_iSup]
    intro u hu
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.mp (hf u hu hs)
    rw [mem_nhdsWithin_iff_eventually] at hB
    filter_upwards [prod_mem_prod hA hB] with nu hnu hmem
    exact hAB ⟨hnu.1, hnu.2 hmem⟩
  exact all.curry.mono fun _ h _ hu => h.self_of_nhdsSet _ hu hu

variable [Slope.API]

theorem flow_window (n : ℕ) (z : Z) (u : ℝ) :
    flow (s.window g n) 0 z u = flow g (p.a n) z (p.a n + u) := by
  rw [Station.window, Slope.flow_window (h.scale n).ne', add_zero]

theorem stays_window {D : Set (V 3)} (n : ℕ) (z : Z) :
    Stays (s.window g n) 0 z p.P D ↔ Stays g (p.a n) z (p.a (n + 1)) D := by
  rw [Station.window, Slope.stays_window (h.scale n).ne', add_zero, p.a_succ]

theorem step_window (n : ℕ) (z : Z) :
    p.step g n z = flow (s.window g n) 0 z p.P := by
  rw [Profile.step, p.a_succ, h.flow_window]

/-- C¹ comparison near any one-step stay in the limiting chamber. -/
theorem tends_step {z : Z} (hz : Stays s.g 0 z p.P p.D) :
    TendsCAt 1 atTop (p.step g) s.step z := by
  have he : p.step g = fun n w => flow (s.window g n) 0 w p.P := by
    funext n w
    exact h.step_window n w
  rw [he]
  exact hz.lives.tendsCAt_slice (hz.along h.conv) tendsto_const_nhds tendsto_const_nhds

theorem b_window (n : ℕ) (z : Z) :
    b g (p.a n) z = s.L n ^ 2 * b (s.window g n) 0 z := by
  rw [Station.window, Slope.b_window, add_zero,
    mul_inv_cancel_left₀ (pow_ne_zero _ (h.scale n).ne')]

theorem nonneg_b_window (n : ℕ) (z : Z) :
    0 ≤ b (s.window g n) 0 z ↔ 0 ≤ b g (p.a n) z := by
  rw [h.b_window, mul_nonneg_iff_of_pos_left (pow_pos (h.scale n) _)]

end GoodBasic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter
