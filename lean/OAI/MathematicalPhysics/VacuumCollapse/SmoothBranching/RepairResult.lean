module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Seam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Closed.RepairClosed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Output
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerRun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Switch

/-!
# Output of whole-face repair

First we describe a generic repair theorem with deck convergence. This
doesn't assume or prove any smoothness beyond the given finite orders.
It works equally well for two spacelike barriers or two null barriers;
the horizon geometry does not enter.

Second, `Closed.PassageOK` assembles the outputs of Repair in the actual
setting (of Theorem A), including those using Graph theory (such as
smoothness away from one generator). It is at Stage In: the exterior
arguments take these outputs as given.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter
open scoped ContDiff Topology NNReal Matrix.Norms.Elementwise
open World PDE Coord

namespace Repair

/-- Pointwise conclusion for a single launch: repaired vacuum metric on a
neighborhood of the protected part, in the gauge. -/
structure Setup.Solved (s : Setup) (g' : V 4 → Mat 4 4) : Prop extends s.Result g' where
  ricci {p : V 4} : p 0 < s.topTime → rim ≤ rad (sp p) → s.depth p ≤ 0 →
    ∀ᶠ q in 𝓝 p, Coord.ricci g' q = s.lam • g' q

/-- At the fold we can even extend the data as vacuum gauge data through a
definite margin. Agreement with `g'` through a positive but non-uniform margin
is enough to glue the development.

Recall the constraint through depth `d` is only asked strictly above the rim.
At rim the agreement has a spatial margin; the spacetime vacuum conclusion
for `g'` is on a neighborhood even at rim points. -/
structure Setup.ShortMatch (s : Setup) (g' : V 4 → Mat 4 4) (d : ℝ) (z : Data) : Prop where
  symm : DataSymm z
  temporal : DataTemporal z
  valid : DataValid s.lam (slice s.S 0) (s.b 0) d z
  match_through : ∃ w > 0, Match (s.b 0) w z (traceData g' 0)

/-- Sequence conclusion: whole-face passage and deck convergence.

In particular if the deck data belong to a Sobolev ball of level `m`, then
so do the returned fold pairs, eventually. We neither ask nor conclude final
spacetime widths are uniform in the launch index.
-/
structure Output (m : ℕ) (D : ℝ) (y : Data) (s : ℕ → Setup)
    (g' : ℕ → V 4 → Mat 4 4) (z : ℕ → Data) : Prop where
  regular : ∃ R, DataBall m y R
  temporal : DataTemporal y
  vac : ∀ᶠ n in atTop, (s n).Solved (g' n)
  pos : 0 < D
  fold : (∀ᶠ n in atTop, (s n).ShortMatch (g' n) D (z n)) ∧
    ∀ ε > 0, ∀ᶠ n in atTop, DataBall m (z n - y) ε

/-- Stable setting for final fold reset. The deck pair `y` satisfies
the constraints with lambda zero, through a definite margin.
`cap` is a predetermined radial bound, needed only at the fold. -/
structure Deck where
  m : ℕ
  lo : ℝ
  L : ℝ≥0
  D : ℝ
  cap : V 3 → ℝ
  S : V 3 → Ein.Settings
  y : Data

variable (d : Deck)

structure Deck.Stable : Prop where
  order : 10 ≤ d.m
  settings : ∃ R, HBall d.m d.S R
  regular : ∃ R, DataBall d.m d.y R
  symm : DataSymm d.y
  temporal : DataTemporal d.y
  pos : 0 < d.D
  room (x : V 3) : rad x = 1 → d.cap x + d.D ≤ stop
  constrained : DataValid 0 d.S d.cap (2 * d.D) d.y

structure Deck.Fits (s : Setup) : Prop where
  protected_part : s.Protected
  order : s.m = d.m
  lo : s.lo = d.lo
  L : s.L = d.L
  ceiling (x : V 3) : rad x = 1 → s.b 0 x ≤ d.cap x
  settings : slice s.S 0 = d.S

/-- Deck comparison for the sequence `s` indexed by launch numbers.
Convergence is in physical units, for the extended wave data. -/
structure Deck.Tends (s : ℕ → Setup) : Prop where
  fits : ∀ᶠ n in atTop, d.Fits (s n)
  lam : Tendsto (fun n => (s n).lam) atTop (𝓝 0)
  trace (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, DataBall d.m (traceData (s n).g 0 - d.y) ε

structure FoldValue where
  repaired : V 4 → Mat 4 4
  fold : Data
  deriving Inhabited

/-- A passage-choice mechanism at the deck, with some admissible pairs.
It can depend on launch number even for fixed `s`, to accommodate
sending tolerance to zero with launch number. -/
structure Bench where
  good : Setup → Prop
  allows : ℕ → Setup → FoldValue → Prop

structure Bench.Valid (b : Bench) (d : Deck) : Prop where
  ready {s} : d.Tends s → ∀ᶠ n in atTop, b.good (s n)
  nonempty {s} : b.good s → ∀ n, ∃ f, b.allows n s f
  works {s} : d.Tends s → ∀ {f : ℕ → FoldValue}, (∀ᶠ n in atTop, b.allows n (s n) (f n)) →
    Output d.m d.D d.y s (fun n => (f n).repaired) (fun n => (f n).fold)
  /-- On perturbing *one* launch, we can make the new fold data approach
  the ones chosen before. -/
  lower {s : ℕ → Setup} {s₀} :
    b.good s₀ → (∀ j, b.good (s j)) →
    Tendsto (fun j => (s j).lam) atTop (𝓝 s₀.lam) →
    (∀ ε > 0, ∀ᶠ j in atTop, ∀ x, rad x = 1 → (s j).b 0 x ≤ s₀.b 0 x + ε) →
    (∀ ε > 0, ∀ᶠ j in atTop, DataBall d.m (traceData (s j).g 0 - traceData s₀.g 0) ε) →
    ∀ {n f}, b.allows n s₀ f →
    ∃ p : ℕ → FoldValue, (∀ j, b.allows n (s j) (p j)) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, DataBall d.m ((p j).fold - f.fold) ε

class API : Prop where
  /-- Whole-face repair with deck control (Al1, Al2.1-3).
  The hypotheses include high-regularity torus extensions, but the
  wave, gauge and constraint requirements are local. -/
  repair {d : Deck} : d.Stable → ∃ b : Bench, b.Valid d

end Repair

namespace Closed

/-- Station data at the fold. -/
def deck [BaseStation] : Repair.Data :=
  Repair.traceData BaseStation.ge 0

open Chambers Helpers Passage

class Ranges [ECore] [Helpers] : Prop where
  lo : radiusAt 1 < Helpers.lo
  model : Helpers.model.r = ECore.Γ
  cap (t : ℝ) (x : V 3) : rad x = 1 →
    Helpers.cap.r (t, x) ≤ ECore.Γ.r (t, x) + ECore.clearance / 2

variable [Run] [Chambers] [Helpers] [BiGauge]

/-- Convenient application of repair theory to E. -/
def situation (Hs : ℕ → Graph.Horizon) (n : ℕ) : Repair.Setup where
  k := Run.seamOrder
  o := o
  lo := lo
  L := L
  lam := Run.lambda n
  g := ge n
  S := BiGauge.e
  H := (Hs n).toRadGraph
  G := gate

class PassageOK [BaseStation] [ECore] [Passage] : Prop where
  /-- Properties of the horizons in E. -/
  graph : Graph.Output Run.seamOrder o period lo L gate cap model ge h
  smooth : ∀ᶠ n in atTop, (h n).Smooth (Iio o)
  /-- Vacuum passage and fold data as above. -/
  repair : Repair.Output (Run.seamOrder + 20) ECore.clearance deck (situation h) repaired fold
  /-- Through the regular generators we have smooth vacuum germs. -/
  smooth_repaired : ∀ᶠ n in atTop, ∀ p : V 4, p 0 < o / 2 → rim ≤ rad (sp p) →
    (h n).gap p ≤ 0 → ((h n).gap p = 0 → (h n).mark p ≠ (h n).star) →
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (repaired n) q

end Closed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
