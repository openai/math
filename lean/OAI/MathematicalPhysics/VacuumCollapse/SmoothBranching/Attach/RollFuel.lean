module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.CBall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStep

/-!
# Repair at the degenerate end: chamberwise interface

For splicing, each chamber is solved independently, running out of the
zero-height end (`west`: **reverse** evolution in I, `east`: forward in E).
The time variable here on either side is expansion time.

The comparison is the interpolated metric with initial repair in a fixed
collar of the rim. We correct it here on the rest of the chamber, not
touching a slightly narrower collar.

* `a` is early; interpolation happens between `a` and `a+D`.
* The plateau goes on through 0. Up through time 3 the comparison must be
  close to the tangent.
* We want output up to time `B` including a suffix from 0 to `B`. This
  suffix of the comparison may be far from the tangent.

Here we allow continuous families parametrized by the interval;
without obstacles we get continuity also for the correction.

We get correction of the size `δ` of the error up to time 3, with
a gain on late windows; how early we need to begin may depend on the
suffix. To do so we take advantage of true expansion stability on the
plateau. After that it's a matter of ordinary finite-time evolution.

References: Ak3.2, Id2 (also e.g. Lc1.2).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise

namespace Roll

inductive Side
  | west
  | east

/-- Chamber metric, without physical scaling. -/
abbrev Glass := V 4 → Mat 4 4

def rev (x : V 4) : V 4 := tx (-x 0) (sp x)

def Side.pull : Side → Cyl.Fabric → Glass
  | .west, g => Coord.pullback rev (Cyl.gi g)
  | .east, g => Cyl.ge g

def R (x : V 4) : ℝ := rad (sp x)
def rim : ℝ := 0.125

/-- Growing spatial coordinate on outflow collars. -/
def Side.dist : Side → V 4 → ℝ
  | .west => fun x => rim - R x
  | .east => fun x => R x - rim

/-- Slightly oversized chambers for reading the comparison. -/
def Side.buffer : Side → Set (V 4)
  | .west => {x | R x ≤ 0.134}
  | .east => {x | R x ∈ Icc 0.122 0.203}

/-- Where we will use output. -/
def Side.work (s : Side) (B : ℝ) : Set (V 4) :=
  {x | x 0 ≤ B ∧ 0 ≤ s.dist x ∧ R x ≤ 0.19}

def phys (g : Glass) : Glass := fun x => Real.exp (2 * x 0) • g x

def Vac (g : Glass) (x : V 4) : Prop :=
  Coord.ricci (phys g) =ᶠ[𝓝 x] 0

structure Geometry (s : Side) (k : ℕ) (g : Glass) : Prop where
  cd : ContDiff ℝ k g
  symm (x) : (g x).IsSymm
  sliced (x) : x ∈ s.buffer → Sliced (g x)
  out (x) : x ∈ s.buffer → R x ∈ Icc 0.122 0.134 ∨ 0.182 ≤ R x →
    ∀ v : V 4, 0 ≤ v 0 → bil (g x) v v ≤ 0 → v ≠ 0 → 0 < fderiv ℝ s.dist x v

/-- Comparison conditions. `g₀` is the tangent, `σ` the fixed collar width.
To budget for the fixed suffix, the comparison must agree there with a `fixed` field. -/
structure Comparison (s : Side) (k : ℕ) (D σ : ℝ) (g₀ : Glass) (δ : ℝ)
    (fixed : Glass) (a : ℝ) (g : Glass) : Prop where
  geometry : Geometry s k g
  close : PDE.CBall k {x | x ∈ s.buffer ∧ x 0 ≤ 3} (g - g₀) δ
  collar (x) : |s.dist x| ≤ σ → Vac g x
  intact (x) : 0 ≤ s.dist x → R x < 0.192 → x 0 ∉ Icc a (a + D) → Vac g x
  suffix (x) : -1 ≤ x 0 → x ∈ s.buffer → g x = fixed x

/-- Result of correction. The only wrinkle in the vacuum assertion is a possible
obstacle (in the round case on the east side). We formulate the assertion with a
past-step test in the corrected metric; this lets us insert pre-regions after
building the horizon. With no obstacle one can take `K = univ`.

`lag` allows for alignment. `ρ` gives decay. -/
structure Corrected (s : Side) (k : ℕ) (obstacle : Set (V 4)) (C lag : ℝ)
    (ρ : ℝ → ℝ) (σ δ B a : ℝ) (g h : Glass) : Prop where
  sliced (x) : x ∈ s.work B → ∀ᶠ y in 𝓝 x, Sliced (h y)
  close : PDE.CBall k (s.work B) (h - g) (C * δ)
  gain (x) : x ∈ s.work B → jnorm k (h - g) x ≤ (ρ (x 0 - a) + δ) * δ
  collar (x) : x ∈ s.work B → s.dist x ≤ σ / 8 → h =ᶠ[𝓝 x] g
  early (x) : x ∈ s.work B → x 0 < a - lag → h x = g x
  vac (K : Set (V 4)) : IsClosed K →
    (∀ x ∈ K ∩ s.work B, x ∉ obstacle ∧ PDE.PastStep h K x) →
    ∀ x ∈ K ∩ s.work B, Vac h x

def input (m : ℕ) := 100 * m

/-- Reserve needed on a side. -/
def Turns (s : Side) (m : ℕ) (g₀ : Glass) (obstacle : Set (V 4)) : Prop :=
  ∀ D > (0 : ℝ), ∀ σ ∈ Ioc (0 : ℝ) 0.001,
  ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∃ lag ≥ (0 : ℝ), ∃ ρ : ℝ → ℝ,
    Tendsto ρ atTop (𝓝 0) ∧
    ∀ δ ∈ Ioc (0 : ℝ) ε, ∀ B ≥ (1 : ℝ), ∀ fixed : unitInterval → Glass,
      (∀ l, Geometry s (input m) (fixed l)) →
      (∀ l, TendsCOn (input m) (𝓝 l) fixed (fixed l) univ) →
      ∀ᶠ a in atBot, ∀ g : unitInterval → Glass,
        (∀ l, Comparison s (input m) D σ g₀ δ (fixed l) a (g l)) →
        (∀ l, TendsCOn 3 (𝓝 l) g (g l) univ) →
        ∃ h : unitInterval → Glass,
          (∀ l, Corrected s m obstacle C lag ρ σ δ B a (g l) (h l)) ∧
          (obstacle = ∅ → ∀ l, TendsCOn 2 (𝓝 l) h (h l) (interior (s.work B)))

/-- On the east side in the round case allow certain points strictly above
the tangent graph as obstacles, up through 0. -/
def obstacle [Setup] [ECore] (s : Side) (margin : ℝ) : Set (V 4) :=
  {x | s = .east ∧ Setup.z.crease = false ∧ x 0 ≤ 0 ∧ margin < ECore.Γ.gap x}

end Roll

open Roll

/-- Both sides of the tangent equipped for rolling. -/
class RollSupport [Setup] [ECore] : Prop where
  turns : ∃ margin > (0 : ℝ), ∀ s : Side,
    Turns s Setup.θ.W (s.pull Setup.g) (obstacle s margin)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach
