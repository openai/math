module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsTide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo.Slide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Face

/-!
# Glider connector wings near the mouths

Simple consequences needed from the A wings near the mouths,
irrespective of other geometry. Here the lines follow gliders
exactly. Going toward the hinge preserves depth and need not
intrude on short-chord regions. Also, tapering lighted wings in
the near region need happen only deep in an aperture.

We also use the glider motion for a width argument preserving
relative depth precision; see `Echoes`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

variable [Zoom] [Request] [Design]

/-- A-wing eligibility near the mouths. -/
structure Tide (b : Ann K) (d : D.Dial K) (w : Wing K) : Prop where
  floor {a} : 0 < w.chart.light a → 0.9 * d.a ≤ b.level (w.chart.pos a)
  level {X Y} : D.Geo.Swoop w X Y →
    b.level X = b.level Y ∨
    (200 * d.Hdiam ≤ b.level X ∧ 200 * d.Hdiam ≤ b.level Y)
  admit {X Y j} : D.Geo.Swoop w X Y →
    b.level Y ≤ 100 * d.Hdiam →
    -1000 ≤ j → j ≤ 1000 → ¬d.Admit b j Y → ¬d.Admit b j X
  canvas (a) : 0 < w.chart.light a → 0 < w.shine a.1 →
    b.level (w.chart.pos a) ≤ 100 * d.Hdiam →
    ¬d.Admit b 430 (w.chart.pos a) → w.canvas a = 1

/-- Further inland in stationary water we can predict swoops even
with respect to the preceding aperture scale. `r` is a level
bound within the quiet region. -/
structure Inland (b : Ann K) (r : K) (prev : D.Dial K) (w : Wing K) : Prop where
  level {X Y} : D.Geo.Swoop w X Y →
    b.level X = b.level Y ∨ (r < b.level X ∧ r < b.level Y)
  admit {X Y j} : D.Geo.Swoop w X Y → b.level Y ≤ r →
    -1000 ≤ j → j ≤ 1000 → ¬prev.Admit b j Y → ¬prev.Admit b j X

/-! ## Echo windows

For the width argument, express a ruling move on a tube via a gap
variable (change in Y). Here are the tests and guarantees we'll use.
-/

variable {B : Type} [Block]

/-- Endpoint relation of interest. -/
structure Close (h : Hall K) (d : D.Dial K) (w : B → Wing K) (obs child : K4) : Prop where
  swoop (i) : D.Geo.Swoop (w i) (h.ann.pocketChart child) (h.ann.pocketChart obs)
  pocket : child ∈ h.ann.pocketBand
  level : child 2 = obs 2
  bounds : 0.9 * d.a ≤ obs 2 ∧ obs 2 ≤ 1.5 * tip h
  turns (j) : -1000 ≤ j → j ≤ 1000 → ¬d.Ap h.ann j (obs 3) → ¬d.Ap h.ann j (child 3)
  shortened : obs 2 ≤ 0.2 * d.Hdiam → ¬d.Ap h.ann 450 (obs 3)

/-- Exact glider movement with gap bound. -/
def Drifts (g : Ann K) (a : K4) (h : K) (b : K4) : Prop :=
  let q := g.pocket a
  let p := q 2
  |h| ≤ 20 * g.a ∧ g.pocket b = g.gauss p (g.ungauss p q + (h/g.a) • g.drift p)

open D.Geo.Echo

abbrev rulingOf (w : Wing K) : DSL.Ruling :=
  ⟨w.chart, w.warp⟩

/-- Window condition for a collection of metrics (including the
singleton case). Require enough depth precision to resolve the
active bands; e.g. a relative test, or even a much weaker depth
test over a missing shortened region. -/
structure Window (b : Ann K) (d : D.Dial K) (nom : B → K4 → KMat 4 4)
    (ζ : ℝ) (p : Stool) : Prop where
  pocket : p.rows ⊆ b.pocketBand
  quiet {t} : t ∈ p.rows → ∀ x, |b.level x| ≤ 2 * |t 2| → ∀ i, nom i x = b.gCart x
  angle : ζ ≤ p.s
  depth {t} : t ∈ p.rows → 0.9 * d.a ≤ t 2 →
    (t 2 ≤ 0.2 * d.Hdiam → ¬d.Ap b 450 (t 3)) →
    Low (p.r - ζ) (t 2)

variable [Forecast]

/-- Every affordable move described by long pings on each good window. -/
def Echoes (h : Hall K) (y : Slip) (nom : B → K4 → KMat 4 4) (w : B → Wing K) : Prop :=
  (∀ i, Made (rulingOf (w i))) →
  ∀ (cost ζ : ℝ), 0 ≤ cost → cost + 1000 * y.dialPrices.Δ ≤ ζ →
  ∀ m : DSL.Move, m.Legal cost →
    ∃ H, ∀ p, Window h.ann y.dial nom ζ p →
      Long h.ann.pocketChart p ζ H (Close h y.dial w) (Drifts h.ann) (rideOp (rulingOf ∘ w) m)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly
