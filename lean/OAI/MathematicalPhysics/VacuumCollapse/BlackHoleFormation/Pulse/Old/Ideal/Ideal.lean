module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Slab

/-!
# First ingoing hypersurface: ideal configurations

Interface for VI §JC2. Before actually adding pulses, we build
a sequence of old configurations around which we can perturb.
The metric in AP gauge occurs both as an exact Schwarzschild expression
and in a thin layer. In that layer it is the
depth and angular variables, not the AP coordinates themselves,
that give a regular limit of the screen metric.

Our depth variable `d` is measured from the static corner of the old
conformal future leg, so is translated by a constant in comparison
to other choices; this convention makes `d=0` and `r=2*m` exactly
equivalent. Here `m` is the radius parameter playing the role of a
target mass; it does not denote the mass of the old configuration.
The `d=0` sphere is still static.

Recall that the cut is one advanced cone, v = const, from ℐ⁻ to CH.
The AP metric is available with margins off this cone as well,
but we need uniform depth margin and convergence only *on* the cone.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter
open SmoothBranching.ADS _root_.Star SmoothBranching.ADS.Star
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open SmoothBranching

/-- The exact expression for the conformal metric in a static region. -/
def SchwarzAt (ε : ℝ) (a : V 4 → Mat 4 4) (q : V 4) : Prop :=
  ∀ ξ η, bil (a q) ξ η =
    -(W q ^ 2 * (1 - 2 * ε * W q)) * ξ 0 * η 0 -
      (ξ 0 * fderiv ℝ W q η + η 0 * fderiv ℝ W q ξ) +
      (fderiv ℝ N q ξ) ⬝ᵥ (fderiv ℝ N q η)

/-- Geometric conditions in AP, required also through a fixed
old-depth margin along the cut. Used together with exact static
normalization near `W=0`. -/
structure ValidAt (k : ℕ∞ω) (a : V 4 → Mat 4 4) (q : V 4) : Prop where
  lt : W q < 2
  metric : Coord.IsMetricAt k a q
  cross (ξ) : bil (a q) (inward q) ξ = -ξ 0
  ricci : 0 < W q → Coord.ricci (fun z => (W z)⁻¹ ^ 2 • a z) q = 0

/-- The chart map to the coordinates of the past piece is also
available on the yet later portion of AP past null infinity. It
continues to see a static metric there. -/
structure Tail (ε t₀ : ℝ) (b : Slab) (g : Fields) : Prop where
  margin : t₀ < b.v
  scri {p : V 4} : t₀ < p 0 → W p = 0 →
    b.past.χ p ∈ NP.scri
  collar {p : V 4} : t₀ < p 0 → W p = 0 → ∀ᶠ q in 𝓝 p,
    ContDiffAt ℝ ∞ b.past.χ q ∧ (jacmat b.past.χ q).det ≠ 0 ∧
    ContDiffAt ℝ ∞ g.R q ∧ 0 < g.R q ∧
    (0 ≤ W q →
      g.R q * g.Ω (b.past.χ q) = W q ∧
      g.a q = (ε * g.R q) ^ 2 • Coord.pullback b.past.χ g.g q) ∧
    ValidAt ∞ g.a q ∧ SchwarzAt ε g.a q

/-- Reciprocal AP radius at depth `d`. -/
def level (m ε d : ℝ) : ℝ := (2 * m - ε * d)⁻¹

def depth (m ε w : ℝ) : ℝ := (2 * m - w⁻¹) / ε

def depthEdge (m ε : ℝ) (b : Slab) (x : V 3) : ℝ :=
  depth m ε (b.edge (dir x))

/-- Screen metric of the conformal solution. -/
def screen (m ε v : ℝ) (a : V 4 → Mat 4 4) (x : ℝ × V 3) : Mat 3 3 :=
  Coord.pullback (fun z => ap v (level m ε x.1) (dir z)) a x.2

def round (x : ℝ × V 3) : Mat 3 3 :=
  Coord.pullback dir (fun _ => 1) x.2

/-- Buffer in the old depth variable. In the construction, `D` is the
limiting CH section and `δ > 0` a common margin for screen convergence. -/
structure Buffered (k : ℕ∞ω) (m ε v : ℝ) (a : V 4 → Mat 4 4)
    (D : V 3 → ℝ) (δ : ℝ) : Prop where
  large : 0.9 < m
  pos : 0 < ε
  roof {n} : rad n = 1 → level m ε (D n + δ) ∈ Ioo 0 2
  valid {n w} : rad n = 1 → w ∈ Icc 0 (level m ε (D n + δ)) →
    ∀ᶠ q in 𝓝 (ap v w n), ValidAt k a q
  static {n w} : rad n = 1 → w ∈ Icc 0 ((2 * m)⁻¹) →
    ∀ᶠ q in 𝓝 (ap v w n), ValidAt ∞ a q ∧ SchwarzAt ε a q

/-- Full center conditions for one slab, before taking the limit. -/
structure Start (k : ℕ∞ω) (m ε : ℝ) (b : Slab) (g : Fields)
    (D : V 3 → ℝ) (δ : ℝ) (r : NP.Rig) (c : Core) (mass : ℝ) : Prop where
  shape : b.Shape k r c.sec
  atlas : Match k ε b g
  joins : Joins b g r c mass
  ref : g.g = r.g0 ∧ g.Ω = r.Ω0
  buffered : Buffered k m ε b.v g.a D δ
  edge {n} : rad n = 1 → depthEdge m ε b n ∈ Ioo 0 (D n + δ / 4)
  tail : ∃ t₀, Tail ε t₀ b g

/-- Buffered convergence at the face. -/
structure Gathers (k : ℕ∞ω) (m : ℝ) (ε : ℕ → ℝ)
    (v : ℕ → ℝ) (a : ℕ → V 4 → Mat 4 4) (D : V 3 → ℝ) (δ : ℝ) : Prop where
  small : Tendsto ε atTop (𝓝 0)
  margin : 0 < δ
  depth_pos {n} : rad n = 1 → 0 < D n
  cd {n} : rad n = 1 → ContDiffAt ℝ k D n
  buffered (i) : Buffered k m (ε i) (v i) (a i) D δ
  tends {n d} : rad n = 1 → d ∈ Icc (-δ) (D n + δ) →
    TendsCAt k atTop (fun i => screen m (ε i) (v i) (a i)) round (d, n)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal
