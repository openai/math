module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.EnergyAPI

/-!
# The leg: conormal estimates

This is an intermediate step on the leg. We have a solution through
the desired range (and a little more), with conormal decay and extra
estimates from the interior vector-field argument. This file also
states some contracts for deducing radiation, ray, and launch results.

Coordinates for the interior estimates are in shifted core units;
retarded times here start at `1` (corresponding to `Band.early`).
The core metric components are physical. Also we have the macroscopic
Canvas coordinates. These have the unshifted time origin. As usual
we measure time in the direction of construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

@[expose] public section
noncomputable section

open Set Filter Ultra Past Align Exit
open Past.LR (t)
open Launch (bh)
open Layer (Window grade)
open scoped ContDiff Real Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ### Conventions -/

/-- LR conormal jet bound, with budget. -/
def CJ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Budget) (k : ℕ) (a : Hy ℝ) (f : Hy (V 4 → E)) (p : Hy (V 4)) : Prop :=
  JetAt B k a (fun z => f (LR.chart p z)) 0

/-- Radial variable. -/
abbrev r (p : V 4) := rad (sp p)

/-- Angular variable. -/
abbrev ang (p : V 4) := dir (sp p)

/-- Covector d(ret). -/
def nullForm (p : V 4) := tx 1 (-ang p)

/-- Error in radiality of the raised covector. -/
def sway (g : Rep) (p : V 4) : V 3 :=
  let v := (g p)⁻¹ *ᵥ nullForm p
  sp v - v 0 • ang p

def projected (i j : Fin 3) (g : Rep) (p : V 4) : ℝ :=
  bil (wavePrincipal (eta 4) g p) (LR.tangent i p) (LR.tangent j p)

/-- Initial time of propagation (shifted core units). -/
def start (b : Band) (R : ℝ) := 2 * R + b.shift

variable [Request] [Design]

section

variable [Moment]

/-- From shifted core to macro coordinates. -/
def rise (b : Band) (p : V 4) := tag (b.unshifted p)

/-- From macro to shifted core coordinates. -/
def sink (b : Band) (q : V 4) := b.shifted (m⁻¹ • q)

/-- Physical representative in shifted core coordinates,
from a compact representative in macro coordinates. -/
def inCore (b : Band) (g : Rep) : Rep := Canvas.phys 1 g ∘ rise b

/-- Region for propagation (before imposing radial bounds). -/
structure Here (b : Band) (R : ℝ) (p : V 4) : Prop where
  lo : start b R ≤ t p
  hi : t p ≤ 5 * r0 / m
  zone : b.full = true ∨ ret p ≤ b.hi (ang p) + 2 * b.gap + b.shift

end

/-! ### Exterior estimates -/

variable [Scene] [Arenas]

/-- Estimates independent of the pulse. -/
class Compass : Prop where
  /-- The non-pulse part, relative to the fill, costs little to
  differentiate (on either side of the pulse). -/
  quiet (b : Band) (u : Use) (p : Hy (V 4))
      (hp : Ev (0 < t p ∧ t p ≤ 5 * r0 / m ∧ r p ∈ Icc (0.8 * t p) (2 * t p)))
      (hl : 1 ≺[bh] t p) :
    Ev (ContDiffAt ℝ ∞ (inCore b (arena.ext u)) p ∧
      ContDiffAt ℝ ∞ (inCore b (arena.orientedFill u)) p) ∧
    ‖pd 0 (inCore b (arena.ext u) - inCore b (arena.orientedFill u)) p‖ ≲[bh] (t p)⁻¹ ^ 2
  /-- Paying also for the fill. -/
  slow (b : Band) (u : Use) (p : Hy (V 4))
      (hp : Ev (1 ≤ ret p ∧ t p ≤ 5 * r0 / m ∧ 0.8 * t p ≤ r p)) (hl : 1 ≺[bh] t p)
      (n : ℕ) :
    CJ bh n (m + (t p)⁻¹ ^ 2) (pd 0 (inCore b (arena.ext u))) p
  /-- On a final annulus. -/
  radial (u : Use) (y : Hy (V 3)) (hy : Ev (rad y ∈ Icc 1.95 3.8)) :
    AllJetAt bh m (fun z => Layer.bad (arena.ext u) (tx 0 z)) y

/-! ### Propagated estimates -/

/-- Estimates on the interior ball. -/
structure Drift (u : Use) (b : Band) (z : Hy Rep) (n : ℕ) (p : Hy (V 4)) : Prop where
  fill : CJ bh n (t p)⁻¹ (inCore b z - inCore b (arena.orientedFill u)) p
  inverse : CJ bh n (m * t p + (t p)⁻¹) (fun q => (inCore b z q)⁻¹ - eta 4) p
  front (hr : Ev (0.8 * t p ≤ r p)) :
    CJ bh n (t p)⁻¹ (inCore b z - inCore b (arena.ext u)) p
  wave (hr : Ev (0.8 * t p ≤ r p)) (i j : Fin 3) (l : ℕ) :
    LR.J n (h ^ l / t p ^ 2) (projected i j (inCore b z - inCore b (arena.ext u))) p
  sharp (hu : ret p ≲ 1) :
    CJ bh n (m + (t p)⁻¹ ^ 2) (sway (inCore b z)) p
  relative (hu : ret p ≲ 1) :
    CJ bh n ((t p)⁻¹ ^ 2) (sway (inCore b z) - sway (inCore b (arena.ext u))) p

/-- From the exit at `c`, a solution `z` reaching the launch region,
with optional exterior update `y`. -/
structure Trip (k : ℕ∞ω) (u : Use) (b : Band) (c : Hy Cabin) (y z : Hy Rep) : Prop where
  ready : Ready k (arena.ext u) b c
  move : Ev (Move (arena.ext u) y)
  valid : Ev (∀ p, Here b c.R p → rise b p ∈ Canvas.ball 1 → Canvas.Valid 1 k z (rise b p))
  agree : Ev (∀ p, Here b c.R p → rise b p ∈ Canvas.ball 1 → ret p ≤ 2 →
    z =ᶠ[𝓝 (rise b p)] y)
  bottom : Ev (∀ p, Here b c.R p → 1 ≤ ret p → t p = start b c.R →
    inCore b z =ᶠ[𝓝 p] c.lrG b)
  estimates {p : Hy (V 4)} {n : ℕ} (hp : Ev (Here b c.R p ∧ 1 ≤ ret p)) (hn : n ≤ k) :
    Drift u b z n p

/-! ### Contracts -/

class SparkAPI : Prop where
  pulse {u : Use} {b : Band} {c : Hy Cabin} {z : Hy Rep} (hf : b.full = true)
      (ht : Trip ∞ u b c (arena.ext u) z) :
    Launch.Spark (arena.ext u) (arena.orientedFill u) z

class MarkerAPI : Prop where
  track {smooth : Bool} {k : ℕ} {u : Use} {b : Band} {c : Hy Cabin}
      {y : Hy Rep} {s : Hy Segment} (hk : 30 ≤ k)
      (ht : Trip (grade smooth (k + 1000)) u b c y s.g)
      (ha : Ev (s.wall.Around (grade smooth k) s.K))
      (hK : Ev (∀ p, Here b c.R p → 1 ≤ ret p → t (rise b p) ≤ 2 * r0 → rise b p ∈ s.K)) :
    Markers k b c y s

class RadiationAPI : Prop where
  calibrate {smooth : Bool} {k : ℕ} {u : Use} {b : Band} {c : Hy Cabin}
      {y z B : Hy Rep} {w : Window} (hk : 30 ≤ k)
      (ht : Trip (grade smooth (k + 1000)) u b c y z) (hB : Ev (Fits y B))
      (hw : w.Ok k)
      (hwin : w.hi = b.hi ∧ w.early = b.early ∧ w.gap = b.gap)
      (he : Emits (grade smooth (cost k)) b c w.news) :
    Layer.LegEnd smooth k w B z
  density {u : Use} {b : Band} {c : Hy Cabin} {z : Hy Rep} (hf : b.full = true)
      (ht : Trip ∞ u b c (arena.ext u) z) :
    Density b c (arena.orientedFill u) z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek
