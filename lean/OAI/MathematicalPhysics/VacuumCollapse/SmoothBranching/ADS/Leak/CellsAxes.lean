module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsYear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CellsLens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootTiming

/-!
# Sliding leak scales

We run a recovery iteration just inside the working widths. Interior
parameters in the iteration are *standard*. Distinct values thus separate
the frequency thresholds by powers. We use families both for the main
leakage argument and for the two isotropic wave estimates.

The purely temporal seam in this file is used to separate the working
gradient from very high frequencies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak

set_option autoImplicit false

@[expose] public section
noncomputable section

open Years RM Ultra Micro

/-- Slide inside a range of estimates. -/
abbrev Slide := Set.Ioo (0 : ℝ) 1

/-- Slots carrying the two axes. `none` is the anisotropic leak detector;
`some s` is the isotropic one for a band of yearly propagation. -/
abbrev SeasonSlot := Option Season

variable [Request] [Design]

section

variable [Moment] [Tempo] [Horizon]

/-- Angular threshold. -/
def axle : SeasonSlot → Slide → ℝ → ℝ
  | none, a, t => N ^ (2 + (0.1 * a.val) * b) * Real.exp (iota * slow t)
  | some .medium, a, t =>
    N ^ ((0.32 + 0.05 * a.val) * zed) * Real.exp (iota * slow t)
  | some .hard, a, t =>

    m⁻¹ * N ^ (-0.45 + 0.06 * a.val) * Real.exp (iota * slow t)
/-- Ordinary threshold. -/
def wheel : SeasonSlot → Slide → ℝ → ℝ
  | none, a, t => P t * N ^ ((-0.6 + 0.1 * a.val) * b)
  | some s, a, t => axle (some s) a t

/-- Temporal seam for gradient work and recovery. -/
def seam (u : Slide) (t : ℝ) : ℝ :=
  P t * N ^ ((-0.05 + 0.04 * u.val) * b)

/-- Ceiling for inverse angular widths. -/
def toll : ℝ := N ^ (-zed / 10)

theorem axle_pos (s : SeasonSlot) (a : Slide) (t : ℝ) : 0 < axle s a t := by
  match s with
  | none | some .medium =>
    exact mul_pos (Real.rpow_pos_of_pos N_pos _) (Real.exp_pos _)
  | some .hard =>
    exact mul_pos (mul_pos (inv_pos.mpr m_pos) (Real.rpow_pos_of_pos N_pos _)) (Real.exp_pos _)

theorem wheel_pos (s : SeasonSlot) (a : Slide) (t : ℝ) : 0 < wheel s a t := by
  cases s with
  | none => exact mul_pos (P_pos _) (Real.rpow_pos_of_pos N_pos _)
  | some s => exact axle_pos ..

theorem seam_pos (u : Slide) (t : ℝ) : 0 < seam u t :=
  mul_pos (P_pos _) (Real.rpow_pos_of_pos N_pos _)

end

theorem toll_pos [Moment] : 0 < toll := Real.rpow_pos_of_pos N_pos _

variable [Scene] [Pace]

section

variable [Span]

/-- Full bandwidth at a sliding pair of widths. -/
abbrev Fine {I : Type} (s : SeasonSlot) (a : Slide) (i : HPane)
    (x : Hy (CField I)) : Prop :=
  FullBw (axle s a (mark i)) (wheel s a (mark i)) x

/-- Conormal bandwidth at the leak widths. -/
abbrev LeanBw {I : Type} (a : Slide) (i : HPane) (x : Hy (CField I)) : Prop :=
  Bw (axle none a (mark i)) (wheel none a (mark i)) x

/-- Live on the region of good transport (negligible on the other halos). -/
def Alive {I : Type} (x : Hy (CField I)) : Prop :=
  ∀ i : HPane, (¬ ∃ j, Active j ∧ Halo i j) → Moot (pane i x)

/-- A field which can be made alive by applying the time weight. -/
def Warm {I : Type} (x : Hy (CField I)) : Prop :=
  ∀ i : HPane, Significant i → (¬ ∃ j, Active j ∧ Halo i j) → Moot (pane i x)

end

section

variable [Moment]

/-- Compact window covering an entire halo. -/
def shelter (i : Pane) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => arc (mark i) (mark j) ≤ d ^ (-3 : ℝ)), tileFn j t

/-- A multiplier ratio at mark i, extended. -/
def rim (w : ℝ → ℝ) (i : Pane) (t : ℝ) : ℝ :=
  shelter i t * (w t / w (mark i))

/-- Shield over inactive times. -/
def shield [Horizon] (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter
      (fun j => mark j < -(3 * L) ∨ tT + 2.8 * L < mark j), tileFn j t

end

/-- Real time multiplier. -/
abbrev clockMul {I : Type} [Period] (w : ℝ → ℝ) : COp I I :=
  scalarOp fun p => w p.1

/-- Smooth multiplier bounds for all time derivatives. -/
abbrev OnTime (A : Hy ℝ) (w : Hy (ℝ → ℝ)) : Prop :=
  Coeff faint A fun p => w p.1

/-- Moderately drifting weights: globally at most polynomial, comparable
on each halo. Some can dip to negligible size, so we
include control only on suitably localized reciprocals. -/
structure Drifting (w : Hy (ℝ → ℝ)) : Prop where
  pos : Ev (∀ t, 0 < w t)
  halo {i j : HPane} (h : Halo i j) : w (mark i) ≐ w (mark j)
  coeff : OnTime (m ^ (-3 : ℝ)) w
  rim_pos (i : HPane) : OnTime 1 (rim w i)
  rim_neg (i : HPane) : OnTime 1 (rim (fun t => (w t)⁻¹) i)

/-- Scale calculus, local lifting of weights, and the active region. -/
class RatioAPI : Prop where
  /-- The pairs are admissible and separated. -/
  axes [Span] [GoodSpan] (s : SeasonSlot) (a : Slide) (t : Hy ℝ) :
    LargeAxes (axle s a t) (wheel s a t)
  boot_axes [Span] [GoodSpan] (t : Hy ℝ) : LargeAxes (bootL t) (bootP t)
  axle_toll [Span] [GoodSpan] (s : SeasonSlot) (a : Slide) (t : Hy ℝ) :
    (axle s a t)⁻¹ ≲[faint] toll
  axle_wheel [Span] [GoodSpan] (s : SeasonSlot) (a : Slide) (t : Hy ℝ) :
    axle s a t ≲[faint] wheel s a t
  axle_lt [Span] [GoodSpan] (s : SeasonSlot) {a a' : Slide} (h : a < a') (t : Hy ℝ) :
    axle s a t ≺[faint] axle s a' t
  wheel_lt [Span] [GoodSpan] (s : SeasonSlot) {a a' : Slide} (h : a < a') (t : Hy ℝ) :
    wheel s a t ≺[faint] wheel s a' t
  seam_lt [Span] [GoodSpan] {u u' : Slide} (h : u < u') (t : Hy ℝ) :
    seam u t ≺[faint] seam u' t

  axle_lt_boot [Span] [GoodSpan] (a : Slide) (t : Hy ℝ) : axle none a t ≺[faint] bootL t
  wheel_lt_boot [Span] [GoodSpan] (a : Slide) (t : Hy ℝ) : wheel none a t ≺[faint] bootP t
  boot_lt_seam [Span] [GoodSpan] (u : Slide) (t : Hy ℝ) : bootP t ≺[faint] seam u t
  seam_lt_P [Span] [GoodSpan] (u : Slide) (t : Hy ℝ) : seam u t ≺[faint] P t

  low_lt_axle [Span] [GoodSpan] (s : Season) (a : Slide) (t : Hy ℝ) :
    s.low ≺[faint] axle (some s) a t
  axle_lt_high [Span] [GoodSpan] (s : Season) (a : Slide) (t : Hy ℝ) :
    axle (some s) a t ≺[faint] s.high
  P_wheel [Span] [GoodSpan] {s : SeasonSlot} (hs : s ≠ some .medium)
      (a : Slide) (t : Hy ℝ) :
    P t ≲[faint] N ^ (0.5 : ℝ) * wheel s a t

  /-- Movement. -/
  axle_flow [Span] [GoodSpan] (s : SeasonSlot) (a : Slide) : Drifting (axle s a)
  wheel_flow [Span] [GoodSpan] (s : SeasonSlot) (a : Slide) : Drifting (wheel s a)
  seam_flow [Span] [GoodSpan] (u : Slide) : Drifting (seam u)
  W_flow [Span] [GoodSpan] : Drifting W
  P_flow [Span] [GoodSpan] : Drifting P

  axle_inv [Span] [GoodSpan] (s : SeasonSlot) (a : Slide) :
    Drifting (fun t => (axle s a t)⁻¹)
  wheel_inv [Span] [GoodSpan] (s : SeasonSlot) (a : Slide) :
    Drifting (fun t => (wheel s a t)⁻¹)

  axle_coeff [Span] [GoodSpan] (s : SeasonSlot) (a : Slide) :
    OnTime toll (fun t => (axle s a t)⁻¹)
  wheel_coeff [Span] [GoodSpan] (s : SeasonSlot) (a : Slide) :
    OnTime toll (fun t => (wheel s a t)⁻¹)
  axle_sharp [Span] [GoodSpan] {s : SeasonSlot} (hs : s ≠ some .medium) (a : Slide) :
    OnTime (N⁻¹) (fun t => (axle s a t)⁻¹)
  wheel_sharp [Span] [GoodSpan] {s : SeasonSlot} (hs : s ≠ some .medium) (a : Slide) :
    OnTime (N⁻¹) (fun t => (wheel s a t)⁻¹)

  axle_log [Span] [GoodSpan] (s : SeasonSlot) (a : Slide) :
    OnTime 1 (fun t => axle s a t * deriv (fun u => (axle s a u)⁻¹) t)
  wheel_log [Span] [GoodSpan] (s : SeasonSlot) (a : Slide) :
    OnTime 1 (fun t => wheel s a t * deriv (fun u => (wheel s a u)⁻¹) t)
  axle_ratio [Span] [GoodSpan] (s : SeasonSlot) (a : Slide) :
    OnTime 1 (fun t => axle s a t / wheel s a t)

  /-- Put on and take off a moderate weight in a halo, modulo
  negligible errors, even where the value at the mark becomes negligible. -/
  rim_on {I : Type} [Fintype I] {w : Hy (ℝ → ℝ)} (hw : Drifting w)
      {i : HPane} {x : Hy (CField I)} (hx : OBall coarse 1 x 1) (ha : Around x i) :
    Moot (clockMul w x - (w (mark i) : ℂ) • clockMul (rim w i) x)
  rim_off {I : Type} [Fintype I] {w : Hy (ℝ → ℝ)} (hw : Drifting w)
      {i : HPane} {x : Hy (CField I)} (hx : OBall coarse 1 x 1) (ha : Around x i) :
    Moot (clockMul (rim (fun t => (w t)⁻¹) i) (clockMul w x) - (w (mark i) : ℂ) • x)

  significant_halo [Span] [GoodSpan] {i j : HPane}
      (hi : Significant i) (h : Halo i j) : Significant j
  hinge_coeff [Span] [GoodSpan] : OnTime 1 hinge
  shelter_coeff (i : HPane) : OnTime 1 (shelter i)
  shield_coeff [Span] [GoodSpan] : OnTime 1 shield
  shield_off [Span] [GoodSpan] : Ev (∀ t, foldTime t ∉ hearth → shield t = 1)

  /-- The live region. -/
  shield_kills [Span] [GoodSpan] {I : Type} [Fintype I] {x : Hy (CField I)}
      (hx : OBall coarse 1 x 1) (ha : Alive x) :
    Moot (clockMul shield x)

  warm_weight [Span] [GoodSpan] {I : Type} [Fintype I] {x : Hy (CField I)}
      (hx : OBall coarse 1 x 1) (ha : Warm x) :
    Alive (clockMul W x)
  warm_deriv [Span] [GoodSpan] {I : Type} [Fintype I] {x : Hy (CField I)}
      (hx : OBall coarse 1 x 1) (ha : Warm x) :
    Moot (clockMul (fun t => deriv W t + (g * sigma + hinge t ^ 2) * W t) x)
  warm_op [Span] [GoodSpan] {I J : Type} [Fintype I] [Fintype J]
      {x : Hy (CField I)} (hx : OBall coarse 1 x 1) (ha : Warm x)
      {T : Hy (COp I J)} (hT : Deep T) (hb : OMB coarse 1 1 T 1) :
    Warm (T x)
  alive_op [Span] [GoodSpan] {I J : Type} [Fintype I] [Fintype J]
      {x : Hy (CField I)} (hx : OBall coarse 1 x 1) (ha : Alive x)
      {T : Hy (COp I J)} (hT : Deep T) (hb : OMB coarse 1 1 T 1) :
    Alive (T x)
  alive_high [Span] [GoodSpan] {I J : Type} [Fintype I] [Fintype J]
      {x : Hy (CField I)} (hx : OBall coarse (full 2) x 1) (ha : Alive x)
      {T : Hy (COp I J)} (hT : Deep T) (hb : OMB coarse (full 1) 1 T 1) :
    Alive (T x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak
