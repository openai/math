module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIBlend

/-!
# The Cartesian exit chart

Interfaces in the extraction of the exit slab
(ADd and ADS exit). Time, space and retarded time here are in core
length units; orientation away from the initial end.

Given a field on the compact core, we are to construct a map from
a lane in a very distant slab, placing the exit in that field.
Use coordinates (t,x) on the lane; in them we will see nearly
Minkowski metric and read the radiation. The lane near its early
end agrees with a fixed exterior placement given by the sleeve.

The excision geometry will be handled separately; in particular
there is no global injectivity condition on this chart. This
contract also works before any exact-vacuum claim is made for
the placed solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Filter Set Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ### Lane geometry -/

def slip (p : V 4) := p 0 - rad (sp p)

def angle (p : V 4) := dir (sp p)

/-- Viewpoint in compact lace coordinates. -/
def Sleeve.view (l : Sleeve) (p : V 4) := tx (l.tick (slip p)) (angle p)

/-- Early-end placement, using the sleeve near its standard rim. -/
def Sleeve.entry (l : Sleeve) (p : V 4) :=
  l.map (plot (slip p) (rad (sp p))⁻¹ (sp p))

namespace Model
variable (m : Model)

/-- Late time, for the finite model; used with nonzero angular input. -/
def late (x : V 3) := m.sl.ret (m.edge x)

def Strip (a u : ℝ) (x : V 3) : Prop :=
  m.sl.early - a ≤ u ∧ (m.quiet = false → u ≤ m.late x + a)

/-- Exit slab with margin `a` in retarded time. In particular, through
the spatial center in the quiet case. In a finite model there will be
no center in this lane for R sufficiently large (regardless of what
`late` would be evaluated at the center's angular argument). -/
def Lane (a R : ℝ) : Set (V 4) :=
  {p | p 0 ∈ Icc R (4 * R) ∧ m.Strip a (slip p) (angle p)}

/-- Calibrated position, in retarded time. -/
def track (q : V 4) := m.line.pos (tx (m.sl.tick (q 0)) (sp q))

end Model

structure PierOK (m : Model) (j : ℕ∞ω) (ρ a R : ℝ)
    (f : Rig) (X : V 4 → V 4) : Prop where
  chart (p) (hp : p ∈ m.Lane a R) :
    let G := Coord.pullback X f.phys p
    X p ∈ interior (m.Room ρ) ∧
      R⁻¹ ^ 3 ≤ f.Ω (X p) ∧
      (∀ᶠ q in 𝓝 p, ContDiffAt ℝ j X q) ∧
      (jacmat X p).det ≠ 0 ∧ Sliced G ∧ G 0 0 < 0
  sleeve (p) (hp : p 0 ∈ Icc R (4 * R))
      (early : |slip p - m.sl.early| ≤ a) :
    X =ᶠ[𝓝 p] m.sl.entry

/-- Chart geometry: Regular and spacetime-oriented-sliceable in the
sense that the slices are spacelike and the time column timelike
(sign can be checked using the early end). Lane positions limit
to Scri or, for slightly padded times, its through extension. -/
structure Pier (m : Model) (j : ℕ∞ω) (ρ a : ℝ) (z : Depth)
    (f : Hy Rig) (X : Hy (V 4 → V 4)) : Prop where
  ok : Ev (PierOK m j ρ a z.R f X)
  bounded (p : Hy (V 4)) (hp : Ev (p ∈ m.Lane a z.R)) (short : slip p ≲ 1) :
    ‖X p - m.line.pos (m.sl.view p)‖ ≺ 1
  late (p : Hy (V 4)) (hp : Ev (p ∈ m.Lane a z.R)) (long : 1 ≺ slip p) :
    ‖X p - m.v‖ ≺ 1

/-- Position in the marker slice, given desired retarded time and angle. -/
def pierAt (R : ℝ) (q : V 4) :=
  tx (2 * R) ((2 * R - q 0) • angle q)

/-- Strong through-marker convergence on bounded retarded times. -/
def PierTends (m : Model) (j : ℕ∞ω) (a : ℝ) (z : Depth) (X : Hy (V 4 → V 4)) : Prop :=
  ∀ q, sp q ≠ 0 → m.Strip a (q 0) (sp q) →
    TendsCAt j uf (fun i => @X i ∘ pierAt (@z.R i)) m.track q

/-! ### Scores of the metric

Near cone, panels use coordinates (scaled retarded time, scaled x).
Fix decaying bounds in panel jets.

The good restriction of the metric (to vectors along retarded
levels) has a better expansion. This is enough both to read news
and to get a gauge bound.
-/

namespace Panel

def into (l : Sleeve) (R U : ℝ) (y : V 4) :=
  let x := R • sp y
  tx (l.early - 1 + U * y 0 + rad x) x

def scale (l : Sleeve) (p : V 4) := slip p - l.early + 1

def center (R : ℝ) (p : V 4) := tx 1 (R⁻¹ • sp p)

/-- Good directions: tangent to retarded time levels. -/
def roll (p : V 4) (i : Fin 3) : V 4 :=
  tx (angle p i) (Pi.single i 1)

/-- Deviation. -/
def offset (g : V 4 → Mat 4 4) (p : V 4) := g p - eta 4

/-- Error after accounting for the shear. -/
def remainder (l : Sleeve) (f : Rig) (g : V 4 → Mat 4 4) (p : V 4) : Mat 3 3 :=
  (Matrix.of fun i j => bil (offset g p) (roll p i) (roll p j)) -
    (2 / rad (sp p)) • (f.cal l).sigma f (l.view p)

/-- Metric estimates, using panel coordinates near the cone and
isotropic coordinates rescaled away from the cone. -/
structure Score (l : Sleeve) (j : ℕ∞ω) (z : Depth)
    (f : Hy Rig) (g : Hy (V 4 → Mat 4 4)) (p : Hy (V 4)) : Prop where
  cone (near : slip p ≺ z.R) (n : ℕ) (low : (n : ℕ∞ω) ≤ j) :
    JetAt z.cheap n z.R⁻¹
      (offset g ∘ into l z.R (scale l p)) (center z.R p) ∧
      JetAt z.cheap n (scale l p / z.R ^ 2)
        (remainder l f g ∘ into l z.R (scale l p)) (center z.R p)
  body (far : z.R ≲ slip p) (n : ℕ) (low : (n : ℕ∞ω) ≤ j) :
    JetAt z.cheap n z.R⁻¹ (fun y => offset g (z.R • y)) (z.R⁻¹ • p)

end Panel

/-! ### Pilot interface -/

/-- Margin chosen from a pad. -/
def padding (δ : ℝ) := δ / 64

/-- An exit-chart construction. -/
abbrev Pilot := Model → ℝ → Rig → V 4 → V 4

structure Drives (X : Pilot) (m : Model) (k j : ℕ∞ω) (ρ a : ℝ)
    (z : Depth) (f : Hy Rig) : Prop where
  pier : Pier m j ρ a z f (X m a f)
  tends (strong : Firm m k ρ f) : PierTends m j a z (X m a f)
  varies (high : k = ∞) :
    Ev (∀ p ∈ m.Lane a z.R, ∀ {ι : Type} {t : Filter ι} {F : ι → Rig},
      Varies m ρ t F f → TendsCAt ∞ t (fun i => X m a (F i)) (X m a f) p)
  score (p : Hy (V 4)) (hp : Ev (p ∈ m.Lane a z.R)) :
    Panel.Score m.sl j z f (Coord.pullback (X m a f) f.phys) p

class PilotAPI : Prop where
  works : ∃ X : Pilot, ∀ {m k ρ z} {f : Hy Rig} {j : ℕ∞ω} {δ},
    Blend m k ρ z f → m.Pad k ρ δ → j + 100 ≤ k → 32 ≤ j →
      Drives X m k j ρ (padding δ) z f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit
