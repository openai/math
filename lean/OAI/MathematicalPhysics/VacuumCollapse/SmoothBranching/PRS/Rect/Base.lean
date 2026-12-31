module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import Mathlib.Topology.UnitInterval

/-!
# The two-sided lens

Central domain in the rectangle construction for the independent-radiation corollary.
Compare PRS VI.B–D. We work in Cartesian spacetime coordinates `(q,y)`, with center at zero.
On each time side there is a chamber chart using a *shrinking* clock τ. Increasing
`-τ` is outward. The logarithmic scale `logSize` agrees with this outward clock on the
respective sides (including on the launch `q=0`, the common rim). The sublevel lens is
open; across the launch its boundary can have a corner.

Here are also the topological notions we use when swapping the interior: compact-open
convergence on the punctured lens, and tracking of an arc of periodic geometries in
recentered windows tending to ever smaller scales. The local predicates `Stops` and
`Fills` ask for the swap only on some smaller lens. Exterior continuation, through a
finite number of scales, will be handled separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Rect

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set Cyl
open scoped Topology ContDiff

/-- Closed time side in physical coordinates. `false`: past. -/
def side (b : Bool) (x : V 4) : Prop := if b then 0 ≤ x 0 else x 0 ≤ 0

def logSize (x : V 4) : ℝ :=
  if x 0 ≤ 0 then -(outof false x 0) else -(outof true x 0)

def lens (T : ℝ) : Set (V 4) := {x | x ≠ 0 ∧ logSize x < T}

def filled (T : ℝ) : Set (V 4) := insert 0 (lens T)

/-- Strict temporal tests. The chamber clock keeps caps spacelike. In a collar
of the rim, chamber radius is also increasing in the inward clock's causal
direction (an inflow condition for the outward evolution). -/
def Tempered (g : Fabric) (x : V 4) : Prop :=
  ∀ (b : Bool) (u : V 4), into b u = x → rad (sp u) ≤ 0.125 →
    (ori .i (PRS.face b g) u).temporal (Pi.single 0 1) ∧
    (0.112 ≤ rad (sp u) → (ori .i (PRS.face b g) u).temporal (tx 0 (sp u)))

/-- Vacuum, sliced by Cartesian time. Used on open sets. -/
structure Clear (n : ℕ∞ω) (g : Fabric) (U : Set (V 4)) : Prop where
  cd : ∀ x ∈ U, ContDiffAt ℝ n g x
  sliced : ∀ x ∈ U, Sliced (met g x)
  vac : ∀ x ∈ U, Coord.ricci (met g) x = 0

structure Sound (n : ℕ∞ω) (g : Fabric) (U : Set (V 4)) : Prop extends Clear n g U where
  tempered : ∀ x ∈ U, Tempered g x

/-- Ancient asymptote by recentering. -/
def Asym (n : ℕ∞ω) (g A : Fabric) : Prop :=
  TendsCOn n atBot (fun k => (g - A) ∘ dy k) 0 X

/-- Timing functions along an arc: increasingly slow, ending at 1 deep
inside; approaching the 0 end at each fixed scale. The two indices are
sequence number and recentering period number. -/
structure Schedule (s : ℕ → ℤ → unitInterval) : Prop where
  fixed (k : ℤ) : Tendsto (fun j => s j k) atTop (𝓝 0)
  tail (j : ℕ) : ∀ᶠ k in atBot, s j k = 1
  step (k : ℕ → ℤ) : Tendsto (fun j => dist (s j (k j + 1)) (s j (k j))) atTop (𝓝 0)

/-- Convergence in recentered windows to the corresponding member
of the arc. Here `p` is the dyadic period. -/
def Tracks (p : ℕ) (n : ℕ∞ω) (W : unitInterval → Fabric) (g : ℕ → Fabric)
    (s : ℕ → ℤ → unitInterval) : Prop :=
  ∀ (j : ℕ → ℕ), Tendsto j atTop atTop →
  ∀ (k : ℕ → ℤ), Tendsto k atTop atBot →
  ∀ a, Tendsto (fun i => s (j i) (k i)) atTop (𝓝 a) →
    TendsCOn n atTop (fun i => g (j i) ∘ dy (k i * p)) (W a) X

def Track (p : ℕ) (n : ℕ∞ω) (W : unitInterval → Fabric) (g : ℕ → Fabric) : Prop :=
  ∃ s, Schedule s ∧ Tracks p n W g s

/-- Compactness in recentered windows (no specified profile). -/
def Deep (n : ℕ∞ω) (g : ℕ → Fabric) : Prop :=
  ∀ (j : ℕ → ℕ), Tendsto j atTop atTop →
  ∀ (k : ℕ → ℤ), Tendsto k atTop atBot →
  ∃ (φ : ℕ → ℕ) (A : Fabric), StrictMono φ ∧
    TendsCOn n atTop (fun i => g (j (φ i)) ∘ dy (k (φ i))) A X ∧ Good A

/-! ## Interior swap predicates

`L` is a regularity loss (covers the minimum input regularity too),
`H` the regularity available from the arc. The new metrics have high
regularity even if the input has only `m` derivatives.
-/

/-- Swap between ancient asymptotes by following an arc, on some
possibly smaller lens (the stop). -/
def Stops (L H p : ℕ) (W : unitInterval → Fabric) : Prop :=
  ∀ (m : ℕ), L ≤ m → m ≤ H →
  ∀ (T : ℝ) (g : Fabric), Sound m g (lens T) → Asym m g (W 0) →
  ∃ R < T, ∃ g' : ℕ → Fabric,
    (∀ i, Sound ↑(H - L : ℕ) (g' i) (lens R)) ∧
    (∀ i, Asym ↑(H - L : ℕ) (g' i) (W 1)) ∧
    TendsCOn ↑(m - L : ℕ) atTop g' g (lens R) ∧
    Track p ↑(m - L : ℕ) W g'

/-- Swap for a regular core on some smaller lens. -/
def Fills (L H : ℕ) (A : Fabric) : Prop :=
  ∀ (m : ℕ), L ≤ m → m ≤ H →
  ∀ (T : ℝ) (g : Fabric), Sound m g (lens T) → Asym m g A →
  ∃ R < T, ∃ g' : ℕ → Fabric,
    (∀ i, Clear ↑(H - L : ℕ) (g' i) (filled R)) ∧
    TendsCOn ↑(m - L : ℕ) atTop g' g (lens R) ∧
    Deep ↑(m - L : ℕ) g'

/-- Continue the swap through any prescribed outer scale, and in the
resolution case finish by smoothing. -/
class SwapAPI : Prop where
  advance {L H p : ℕ} {W : unitInterval → Fabric} (hs : Stops L H p W) (hp : 0 < p) :
    ∀ (m : ℕ), L + 256 ≤ m → m ≤ H →
    ∀ (T : ℝ) (g : Fabric), Sound m g (lens T) → Asym m g (W 0) →
    ∀ R < T, ∃ g' : ℕ → Fabric,
      (∀ i, Sound ↑(H - (L + 256) : ℕ) (g' i) (lens R)) ∧
      (∀ i, Asym ↑(H - (L + 256) : ℕ) (g' i) (W 1)) ∧
      TendsCOn ↑(m - (L + 256) : ℕ) atTop g' g (lens R) ∧
      Track p ↑(m - (L + 256) : ℕ) W g'
  resolve {L H : ℕ} {A : Fabric} (hf : Fills L H A) :
    ∀ (m : ℕ), L + 256 ≤ m → m ≤ H →
    ∀ (T : ℝ) (g : Fabric), Sound m g (lens T) → Asym m g A →
    ∀ R < T, ∃ g' : ℕ → Fabric,
      (∀ i, Clear ∞ (g' i) (filled R)) ∧
      TendsCOn ↑(m - (L + 256) : ℕ) atTop g' g (lens R) ∧
      Deep ↑(m - (L + 256) : ℕ) g'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Rect
