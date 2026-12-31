module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastLaunchUpdate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchCanvasEmpty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryRecentre
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryStress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale

/-!
# Interface to the final propagation, through reflection

See ADg–ADi. We start with the leg solution on the final annulus in the canvas,
and the smooth comparator B reaching the wall. Either time direction, using
construction time. After fixing B we have a clock. After fixing also
a finite window on the leg we get a piece, together with stress limits on
the window at that clock. This works after a small warp of the cylinder marking.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

@[expose] public section
noncomputable section

open Set Filter
open Ultra
open scoped Topology ContDiff Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ## Precision -/

/-- Boolean `smooth`, and a number of orders for estimates; how regular are the fields? -/
def grade (smooth : Bool) (k : ℕ) : ℕ∞ω := if smooth then ∞ else k

/-- Estimate/regularity budget. -/
def cost (k : ℕ) : ℕ := (k + 1) * 10 ^ 12

/-! ## The strip and entry seam -/

/-- Geodesic radius x for the compact empty spatial geometry. -/
def radius (p : V 4) := rad (sp p)

def angle (p : V 4) := dir (sp p)

/-- Choice of clocks after marking. -/
class Clocks [Request] [Design] [Scene] where
  offset : Pol → Hy Rep → Hy (cyl → cyl) → Hy (sph 2 → ℝ)

export Clocks (offset)

variable [Request] [Design]

/-- Fixed target for passage to the limit. Radiation signal through
`hi`; margin (`gap`) before the end of the input data; `early` at
or below which there is no news and the comparator applies. -/
structure Window where
  hi : V 3 → ℝ
  gap : ℝ
  early : ℝ
  news : V 4 → Mat 3 3

structure Window.Ok (w : Window) (k : ℕ) : Prop where
  pos : 0 < w.gap
  cd : ∀ θ, rad θ = 1 → ContDiffAt ℝ 12 w.hi θ
  before : ∀ θ, rad θ = 1 → w.early ≤ w.hi θ
  news_cd : ∀ θ, rad θ = 1 → ∀ u ≤ w.hi θ + w.gap,
    ContDiffAt ℝ k w.news (tx u θ)
  news_stf : ∀ θ, rad θ = 1 → ∀ u ≤ w.hi θ + w.gap,
    (w.news (tx u θ)).IsSymm ∧ w.news (tx u θ) *ᵥ θ = 0 ∧ (w.news (tx u θ)).trace = 0
  news_zero : ∀ θ, rad θ = 1 → ∀ u ≤ w.early, w.news (tx u θ) = 0

section
variable [Moment]

/-- Retarded time in core units on the leg. -/
def ret (p : V 4) := (p 0 - radius p) / m

/-- Leg solution required here. -/
def Window.strip (w : Window) : Set (V 4) :=
  {p | p 0 ∈ Icc (1.95 * r0) (3.4 * r0) ∧ radius p ∈ Icc (1.9 * r0) (π / 2) ∧
    ret p ≤ w.hi (angle p) + w.gap}

/-- Band on the seam (`c` zero for inner bound, gap for outer bound). -/
def Window.seam (w : Window) (c : ℝ) : Set (V 4) :=
  {p | p 0 = 2 * r0 ∧ radius p ∈ Icc (1.9 * r0) (π / 2) ∧ ret p ≤ w.hi (angle p) + c}

/-- Bottom port for the final piece: solution `g` at the end of the leg. -/
def port (g : Rep) (E : Set (V 4)) : Port where
  W := Canvas.wall 1 g
  S := E
  t p := p 0 - 2 * r0

/-- Comparator required here. -/
def shoe : Set (V 4) :=
  {p | p 0 ∈ Icc (1.9 * r0) (radius p + 0.05 * r0) ∧ radius p ≤ π / 2}

def eps := m / r0

/-- Annular coordinates: retarded time u, spatial point in annular units. -/
def ann (p : V 4) : V 4 :=
  tx (r0 * radius p + m * p 0) (r0 • sp p)
end

/-! ## Asymptotic inputs -/

section
variable [Moment]

def physAnn (g : Rep) (p : V 4) := Canvas.phys 1 g (ann p)

/-- Longitudinal slots of the inverse metric: the raised retarded-time
differential (before scaling by `m`) modulo the radial null-ray model
direction. We represent a vector modulo this direction by the spatial
vector obtained by setting its time component to zero in that class. -/
def bad (g : Rep) (p : V 4) : V 3 :=
  let v := (physAnn g p)⁻¹ *ᵥ tx 1 (-angle p)
  sp v - v 0 • angle p

/-- r times the screen-TF part of the metric difference,
r being the radius in core units. -/
def wave (bg g : Rep) (p : V 4) : Mat 3 3 :=
  (radius p / eps) • scrTF (angle p) (physAnn g p - physAnn bg p)

def discrepancy (w : Window) (bg g : Rep) (p : V 4) : Mat 3 3 :=
  pd 0 (wave bg g) p - w.news (tx (p 0) (angle p))

end

section
variable [Scene]

/-- Losses polynomial in 1/h. -/
abbrev P : Budget := .poly 0 h⁻¹
/-- Losses polynomial in 1/M. -/
abbrev MP : Budget := .poly 0 M⁻¹

/-- Exterior background in canvas. -/
structure Ahead (B : Hy Rep) : Prop where
  valid : Ev (∀ p ∈ shoe, Canvas.Valid 1 ∞ B p)
  empty : ∀ p : Hy (V 4), Ev (p ∈ shoe) → ∀ j : ℕ,
    jnorm j (fun q => B q - Canvas.emptyMetric q) p ≲ M ^ (0.01 : ℝ)
  radial : ∀ y : Hy (V 3), Ev (rad y ∈ Icc 1.95 3.8) → ∀ j : ℕ,
    jnorm j (fun z => bad B (tx 0 z)) y ≲[P] m

/-- Two comparator solutions within core scale up to MP. -/
def Twins (B B' : Hy Rep) : Prop :=
  ∀ p : Hy (V 4), Ev (p ∈ shoe) → ∀ j : ℕ, jnorm j (fun q => B q - B' q) p ≲[MP] m

/-- Leg on a window. Physical metric difference bounds and convergence
to news, through finite order. -/
structure LegEnd (smooth : Bool) (k : ℕ) (w : Window) (B g : Hy Rep) : Prop where
  window : w.Ok k
  valid : Ev (∀ p ∈ w.strip, Canvas.Valid 1 (grade smooth k) g p)
  agree : Ev (∀ p ∈ w.strip, ret p ≤ w.early → g p = B p)
  estimates : ∀ p : Hy (V 4), Ev (ann p ∈ w.strip) → p 0 ≲ 1 →
    (jnorm k (fun q => physAnn g q - physAnn B q) p ≲[P] eps) ∧
    (jnorm k (fun q => bad g q - bad B q) p ≲[P] eps ^ 2) ∧
    (jnorm (k - 1) (discrepancy w B g) p ≺ 1)

/-! ## Markings and clocks -/

/-- Error in the cylinder map relative to pure shift, in preferred cylinder chart. -/
def markError (T : ℝ) (b : cyl → cyl) (q : cyl) : V 3 → V 4 :=
  fun x => let y := (cyl.chart q).symm x
           cylMap (b y) - cylMap y - tx T 0

/-- A small change of cylinder marking, besides a time shift. -/
structure Adjusted (T : Hy ℝ) (b : Hy (cyl → cyl)) : Prop where
  warp : Ev (∃ z, IsWarp b z)
  small : ∀ q : Hy cyl, q.1 ≲ 1 → ∀ j : ℕ,
    jnorm j (markError T b q) (cyl.chart q q) ≲[MP] m

def reorient {M : Mfd 4} (p : Pol) (W : Wall M) : Wall M :=
  match p with
  | .past => W.reverse
  | .future => W

open Tangent
variable [Clocks]

/-- Calibration. In `timing`, measuring against launch time
(`T - r0` rather than `T`; this difference is infinitesimal). -/
class ClockAPI : Prop where
  pure_shift (T : Hy ℝ) : Adjusted T (cylShift T)
  center {T : Hy ℝ} {b : Hy (cyl → cyl)} (hb : Adjusted T b) (k : ℕ) :
    Ev (∀ θ, |(b (0, θ)).1 - (T - r0)| < tol k)
  smooth (p : Pol) {T : Hy ℝ} {B : Hy Rep} {b : Hy (cyl → cyl)}
      (hB : Ahead B) (hb : Adjusted T b) :
    Ev (Cd (sph 2) line ∞ (offset p B b))
  timing (p : Pol) {T : Hy ℝ} {B : Hy Rep} {b : Hy (cyl → cyl)}
      (hB : Ahead B) (hb : Adjusted T b) (k : ℕ) :
    Ev (ClockClose k (tol k) (offset p B b) (fun _ => T - r0 + p.sign * (π / 2)))
  sync (p : Pol) {T : Hy ℝ} {B B' : Hy Rep} {b b' : Hy (cyl → cyl)}
      (hB : Ahead B) (hb : Adjusted T b) (hB' : Ahead B') (hb' : Adjusted T b')
      (twins : Twins B B') (k : ℕ) :
    Ev (ClockClose k (shiftTol m k) (offset p B b) (offset p B' b'))

end

/-! ## Piece -/

/-- A piece in a single chart plus a solution on a neighborhood. -/
structure Passage where
  W : Wall (flat 4)
  U : Set (V 4)
  K : Set (V 4)
  E : Set (V 4)

def Passage.piece (P : Passage) : Piece :=
  ⟨flat 4, P.W, P.K, P.E⟩

def Passage.finalWall (P : Passage) (p : Pol) (b : cyl → cyl) :=
  (reorient p P.W).remark b

structure Passage.Good [Moment] (P : Passage) (k : ℕ∞ω) (p : Pol) (b : cyl → cyl)
    (w : Window) (g : Rep) : Prop where
  ok : P.piece.Ok k
  bottom : P.piece.Bottom k (port g P.E) (fun x => x)
  contains : w.seam 0 ⊆ P.E
  within : P.E ⊆ w.seam w.gap
  subset : P.K ⊆ P.U
  good : P.W.Good k P.U
  finalGood : (P.finalWall p b).Good k P.U

open Tangent

variable [Scene] [Clocks]

/-- Piece from leg to wall; emits signal to order `k`. -/
structure Report (smooth : Bool) (k : ℕ) (p : Pol) (b : Hy (cyl → cyl))
    (w : Window) (B g : Hy Rep) (P : Hy Passage) : Prop where
  good : Ev (P.Good (grade smooth k) p b w g)
  pulse : ∀ l : ℕ, Ev (∀ q : cyl, -(l : ℝ) ≤ q.1 → q.1 ≤ w.hi q.2.1 →
    Pulse ((P.finalWall p b).dom P.K) ((P.finalWall p b).stress P.U)
      m p (offset p B b) (radiation w.news) k (tol l) q)

-- Actual advance API (producing Report plus ray information): see `Advance`.

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer
