module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolDefs

/-!
# Escape certificates

The symbols used for positivity in ADS `yescape`.

* `Pen.w` is a scalar time weight.
* `Pen.q` is a test symbol in a chart. It looks like
  `w * (f / |τ|) ^ (2D+1)` near the cone, for `f` as in `yescape`.
  At the wall it has to be independent of the normal frequency,
  **not** necessarily compact in ratios by `τ`.
* `Pen.mic` is the isotropic (global) version, used to compensate for
  differentiating the chart cutoff.
* For `Pen.rate` we are targeting extra positivity at some points,
  with corresponding allowances.

These are at order zero since we will directly test a differentiated
equation. To take account of this normalization, the positivity
conclusion uses `wind`: applying it to a symbol gets the Poisson
bracket with `τ ^ (2D+1) * q`, divided by `τ ^ (2D)`.

This file only specifies general conditions; positivity hypotheses on
the root or Hessian are given separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Micro Ultra RM Years
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Request] [Design]

section Intervals

variable [Moment] [Horizon]

/-- Interval with room for extracting a tail. -/
def warm : Set ℝ := Set.Icc (-0.95 * L) (tT - 0.01 * L)

/-- Smaller interval, where the residual equation is required. -/
def stage : Set ℝ := Set.Icc (-0.90 * L) (tT - 0.03 * L)

/-- Where the weight is supported. -/
def ink : Set ℝ := Set.Icc (-0.85 * L) (tT - 0.06 * L)

/-- Where we ask for positivity.
On the left it suffices to reach a little before the tail can be nonzero. -/
def lit : Set ℝ := Set.Icc (-0.70 * L) (tT - 0.05 * L)

/-- Target interval for the improved bound. -/
def target : Set ℝ := Set.Icc (-0.80 * L) (tT - 0.10 * L)

end Intervals

/-! ### Chart conventions -/

/-- Actual temporal frequency, given the covector in chart coordinates. -/
def tick (p : V 4) : ℝ := -p 0 / 8

/-- A point with a choice of patch. -/
structure Site where
  s : Patch
  x : V 4

/-- Side of the wall; using `true` on the wall. -/
def face (y : ESU) : Bool := decide (0 ≤ ESU.z y)

namespace Site
variable (j : Site)

def pt := j.s.pt j.x

def wall : Prop := ESU.z j.pt = 0

def side : Bool := face j.pt

/-- Where the pointwise conditions will be imposed. -/
def active [Moment] [Horizon] : Prop :=
  ‖j.x‖ ≤ 1/4 ∧ foldTime j.pt.1 ∈ lit

def freq (p : V 4) := j.s.freq j.x *ᵥ p

/-- Partial derivative in the chart. -/
def partialAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ESU → E) (i : Fin 4) :=
  fderiv ℝ (fun y => f (j.s.pt y)) j.x (Pi.single i 1)

end Site

open Classical in
/-- Pointwise budget. At the wall we ask for much finer control of the costs.
Away from the wall we will be able to work modulo negligible errors. -/
def toll [Scene] (j : Hy Site) : Budget := if Ev j.wall then faint else coarse

/-- Chart phase-space tangent for testing escape:
`a ↦ τ {a, q} + (2D+1) q ∂ₜa`. -/
def wind (q : PS 4 → ℝ) (z : PS 4) : PS 4 :=
  ((fun i => - tick z.2 * pξ i q z) + Pi.single 0 (((2:ℝ) * D + 1) * q z / 8),
   fun i => tick z.2 * px i q z)

/-- Action of `wind`. -/
def blow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : PS 4 → ℝ) (a : PS 4 → E) (z : PS 4) :=
  fderiv ℝ a z (wind q z)

/-! ### Escape certificate -/

/-- Symbols for positivity and data for quantifying the positive margin. -/
structure Pen where
  /-- Scalar weight. -/
  w : ℝ → ℝ
  /-- Global isotropic symbol. -/
  mic : ESU → V 4 → ℝ
  /-- Local symbols, for `τ ≠ 0`. -/
  q : Patch → PS 4 → ℝ
  /-- Desired extra margin (especially important at the wall).
  No regularity required. -/
  rate : Site → ℝ

/-- Order-zero homogeneity (no condition at zero). -/
def Conic {E : Type} (a : ESU → V 4 → E) : Prop :=
  ∀ y p (r : ℝ), p ≠ 0 → 0 < r → a y (r • p) = a y p

namespace Pen
variable (P : Pen)

def cash (j : Site) := P.w j.pt.1

def margin (j : Site) := P.cash j * P.rate j

def diff (j : Site) (p : V 4) : ℝ :=
  P.q j.s (j.x, p) - P.mic j.pt (j.freq p)

/-- Some internal conditions. -/
structure Rules [Moment] [Horizon] : Prop where
  nonneg (t) : 0 ≤ P.w t
  w_zero (t) : foldTime t ∉ ink → P.w t = 0
  mic_zero (y : ESU) (p) : foldTime y.1 ∉ ink → p ≠ 0 → P.mic y p = 0
  conic : Conic P.mic
  q_conic (s) (x p : V 4) (r : ℝ) : ‖x‖ ≤ 1/4 → tick p ≠ 0 → 0 < r →
    P.q s (x, r • p) = P.q s (x, p)
  /-- At the wall the symbol does not use normal frequency. -/
  normal (j : Site) (p : V 4) (r : ℝ) : ‖j.x‖ ≤ 1/4 → j.wall → tick p ≠ 0 →
    P.q j.s (j.x, p + Pi.single 3 r) = P.q j.s (j.x, p)

end Pen

variable [Scene]

/-- Pointwise costs for the certificate. -/
structure Margin (P : Hy Pen) (j : Hy Site) : Prop where
  rate_ge : Ev (1 ≤ P.rate j)
  size : P.margin j ≲[coarse] 1
  mic (p : Hy (V 4)) (hp : Ev (tick p ≠ 0)) :
    |P.mic j.pt (j.freq p)| ≲[toll j] P.cash j
  q (p : Hy (V 4)) (hp : Ev (tick p ≠ 0)) :
    AllJetAt (toll j) (P.cash j)
      (fun h => P.q j.s (j.x, p + tick p • h)) 0
  px (p : Hy (V 4)) (hp : Ev (tick p ≠ 0)) (i : Fin 4) :
    AllJetAt (toll j) (P.margin j)
      (fun h => px i (P.q j.s) (j.x, p + tick p • h)) 0

/-- The certificate has the required regularity, support, structure,
target weight and pointwise costs. -/
structure Policy [Span] (P : Hy Pen) : Prop where
  rules : Ev P.Rules
  w : Coeff coarse 1 (fun y => P.w y.1)
  target (t : Hy ℝ) (ht : Ev (foldTime t ∈ target)) : 1 ≲[coarse] P.w t
  mic : Symbol coarse 1 0 P.mic
  jet (j : Hy Site) (hx : Ev (‖j.x‖ ≤ 1/4))
      (p : Hy (V 4)) (hp : Ev (tick p ≠ 0)) :
    AllJetAt coarse 1
      (fun h : PS 4 => P.q j.s (j.x + h.1, p + tick p • h.2)) 0
  margin (j : Hy Site) (hj : Ev j.active) : Margin P j

/-- Pointwise costs for one-sided coefficients, including the smallness
requirements on the jump to allow freezing up to the wall. -/
structure Stitch {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Hy Pen) (j : Hy Site) (f : Hy (Bool → ESU → E)) : Prop where
  val : ‖f j.side j.pt‖ ≲[toll j] 1
  deriv (i : Fin 4) : ‖j.partialAt (f j.side) i‖ ≲[toll j] P.rate j
  jump (hw : Ev j.wall) :
    ‖f false j.pt - f true j.pt‖ ≲[faint] N ^ (-kap)
  jump_deriv (hw : Ev j.wall) (i : Fin 4) :
    ‖j.partialAt (f false) i - j.partialAt (f true) i‖ ≲[faint] P.rate j * N ^ (-kap)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape
