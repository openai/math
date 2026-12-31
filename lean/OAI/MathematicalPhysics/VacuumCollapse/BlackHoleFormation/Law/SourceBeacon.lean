module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourceCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManTendsMetric

/-!
# Emitters in chamber coordinates

Their intervals have future endpoint 0. They include the two marked emitters
and a C¹ arc (VI §§20, 30); compare Paper V on a limiting Jacobi map (not
claimed here). We launch on a common fixed late time slice, and show
tracking of position and spatial momentum profiles (value convergence, not
parameter derivatives). The sharp clock and curvature profile conclusions
are packaged in `Carrier.Good`; only vanishing, not a rate, is asserted for
the curvature profile error.

The two time scales are

* `c.decay`: remaining proper time is comparable to `exp(-c.decay * t)`;
* `ρ`: length scale `exp(-ρ * t)`.

We give a reference model and its ray to pin down all scales. In particular,
with normalized calendar `ρ * t` and writing the mean log spatial frequency
(magnitude of spatial momentum) change on the marked reference orbit per
unit normalized time as `-κ`, we have

`κ = 2 - c.decay/ρ`.

The period in normalized time is `ρ * c.T`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Filter Set SmoothBranching.Graph
open scoped Topology ContDiff Matrix.Norms.Elementwise
open SmoothBranching.ADS.Star (Core)

open SmoothBranching.World
open scoped Matrix

structure Beacon where
  carrier : Bool → Carrier

instance : Nonempty Beacon := ⟨⟨fun _ => ⟨0, fun _ => ⟨0, 0⟩⟩⟩⟩

namespace Beacon

def a (b : Beacon) (i : Bool) : ℝ := (b.carrier i).a

def γ (b : Beacon) (i : Bool) := (b.carrier i).γ

def emit (b : Beacon) (i : Bool) := (b.carrier i).base

structure Live (b : Beacon) (c : Core) : Prop where
  emitter (i) : (Lor.ofSlice c.gi).IsEmitter (interior iCoords) false i (b.a i) (b.γ i)
  plus (i) (B : ℝ) : ∃ᶠ s in 𝓝[<] 0, B < (Lor.ofSlice c.gi).kretsch (b.emit i s)
  minus (i) (B : ℝ) : ∃ᶠ s in 𝓝[<] 0, (Lor.ofSlice c.gi).kretsch (b.emit i s) < B
  tip (i) : Tendsto (fun s => b.emit i s 0) (𝓝[<] 0) atTop

/-- One limiting interior model and momentum normalization, including its
marked null ray given in calendar parametrization (one period). `v` is
the affine velocity, with phase unspecified. -/
structure Source where
  g : V 4 → Mat 4 4
  x : ℝ → V 3
  v : ℝ → V 4

namespace Source
variable (m : Source)

def p (t : ℝ) := tx t (m.x t)

def momentum (t : ℝ) := sp (m.g (m.p t) *ᵥ m.v t)

structure Valid (c : Core) (ρ : ℝ) : Prop where
  sees : ∃ A > (0 : ℝ), ∀ q, sp q ∈ disk →
    TendsCAt 2 atTop
      (fun n : ℕ => Coord.window c.gi (n * c.T) (A * Real.exp (-ρ * (n * c.T))))
      m.g q ∧ Sliced (m.g q)
  periodic (q : V 4) :
    m.g (tx c.T 0 + q) = Real.exp (-ρ * c.T) ^ 2 • m.g q
  ray : ∀ t ∈ Icc 0 c.T,
    m.x t ∈ interior disk ∧
    bil (m.g (m.p t)) (m.v t) (m.v t) = 0 ∧ 0 < m.v t 0 ∧
    HasDerivAt m.p ((m.v t 0)⁻¹ • m.v t) t ∧
    HasDerivAt m.v ((m.v t 0)⁻¹ • -Coord.christApply m.g (m.p t) (m.v t) (m.v t)) t
  pos : m.x 0 = c.x
  fixed : m.x c.T = m.x 0
  scale : m.v c.T = Real.exp (c.decay * c.T) • m.v 0
  nonzero : ∀ t ∈ Icc 0 c.T, m.momentum t ≠ 0
  freq : m.momentum c.T =
    Real.exp (-(2 * ρ - c.decay) * c.T) • m.momentum 0

end Source

/-- Launch data. -/
def launch (e : Carrier) := (e.base e.a, (e.γ e.a).vec)

/-- The actual emitter tracks model position and momentum.
Take seam samples at any fixed phase (with continuous convergence over phase).
The actual normalization is `B`: after removing the seam-by-seam model
redshift, observed momenta approach `B` times model momenta.
Starting data are regular right limits. -/
structure Tracks (e : Carrier) (m : Source) (c : Core) (ρ t₀ B : ℝ) : Prop where
  start : e.time e.a = t₀
  inside : e.base e.a ∈ interior iCoords
  launches : Tendsto (fun s => (e.base s, (e.γ s).vec)) (𝓝[>] e.a) (𝓝 (launch e))
  tracks : ∃ f : ℝ → ℝ, (∀ t > t₀, f t ∈ Ioo e.a 0 ∧ e.time (f t) = t) ∧
    ∀ u ∈ Icc 0 c.T,
      Tendsto (fun q : ℕ × ℝ =>
        let s := f (q.1 * c.T + q.2)
        (sp (e.base s), Real.exp ((2 * ρ - c.decay) * (q.1 * c.T)) •
          sp (c.gi (e.base s) *ᵥ (e.γ s).vec)))
        (atTop ×ˢ 𝓝 u) (𝓝 (m.x u, B • m.momentum u))

def span := Icc 0 (Real.log 2)

structure Arc (c : Core) (ρ : ℝ) (b : Beacon) (m : Source) (arc : ℝ → Carrier) : Prop where
  marked : arc 0 = b.carrier true
  timelike : ∀ z ∈ span, (arc z).Good (Lor.ofSlice c.gi) ρ c.T c.decay true
  tracks : ∃ B > 0, ∃ t₀ : ℝ,
    Tracks (b.carrier false) m c ρ t₀ B ∧
    ∀ z ∈ span, Tracks (arc z) m c ρ t₀ (B * Real.exp z)
  inj : InjOn (launch ∘ arc) span
  immersion : ∀ z ∈ span,
    ContDiffAt ℝ 1 (launch ∘ arc) z ∧ deriv (launch ∘ arc) z ≠ 0

structure Valuable (b : Beacon) (c : Core) (ρ : ℝ) : Prop extends b.Live c where
  carried (i : Bool) : (b.carrier i).Good (Lor.ofSlice c.gi) ρ c.T c.decay i
  arc : ∃ m : Source, m.Valid c ρ ∧ ∃ arc, Arc c ρ b m arc

end Beacon

structure RangeBound (c : Core) (ρ : ℝ) : Prop where
  i : ∃ C : ℝ, ∀ p ∈ iCoords,
    Real.log (1 + |(Lor.ofSlice c.gi).kretsch p|) ≤ 4 * ρ * p 0 + C
  e : ∃ C : ℝ, ∀ p ∈ eCoords,
    Real.log (1 + |(Lor.ofSlice c.ge).kretsch p|) ≤ 4 * ρ * (-p 0) + C

/-- Bounded-above function marking finite duration in I. -/
def Steep (c : Core) : Prop :=
  ∃ f : V 4 → ℝ, ∀ p ∈ iCoords, f p ≤ 0 ∧ ContDiffAt ℝ 1 f p ∧
    ∀ v, (Lor.ofSlice c.gi).causal p v → Real.sqrt (-bil (c.gi p) v v) ≤ fderiv ℝ f p v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
