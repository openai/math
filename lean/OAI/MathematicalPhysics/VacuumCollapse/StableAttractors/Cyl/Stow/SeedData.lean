module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthStowCompatibility

/-!
# Stow seed fields

These are the analytic conditions on the candidate from
exterior continuation (X). To
invoke Stow, they must be supplemented by the geometric conditions of
`Sixth.Stow.Seed`.

* From Outer, we need high regularity on the working cylinder, vanishing
  gauge residual and linearized solution decay seen there.
* For the interior, take the **closed** interior cylinder of radius 1.
  Region outside the working cylinder is transient, as witnessed
  by a periodic height function (separately).
* In the exterior, we need exact reduced equation through a layer beyond
  the actual horizon. Which set must be reached is specified separately.
  No cap stabilization yet. We retain auxiliary damping on whole cylinder.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow

set_option autoImplicit false

open ER Set Filter Topology

/-- Observation decay as needed from Outer. Arbitrary linearized solution
on the forward part of the working cylinder. No bounds on it. -/
def ObsDecay (s : Settings) (g : TenF) (W : Set (X 4)) (L : ℝ) (n : ℕ) : Prop :=
  ∀ h : TenF,
    COn n h (W ∩ {x | 0 ≤ x 0}) →
    (∀ x ∈ W, 0 ≤ x 0 → (s.repeated 0 L).linF g h x = 0) →
    ∀ x ∈ W, x 0 ∈ Icc 0 L →
      Tendsto (fun k : ℕ => shift (k * L) h x) atTop (𝓝 0)

/-- Outer hypotheses on one working cylinder `W`, as needed for Stow.
Pick n high enough for uniqueness/decay; W can include its rim. -/
def Working (s : Settings) (g : TenF) (W : Set (X 4)) (L : ℝ) (J : ℕ) : Prop :=
  ∃ n : ℕ, 100 * J ≤ n ∧ COn (2 * n : ℕ) g W ∧
    (∀ x ∈ W, (s.repeated 0 L).C g x = 0) ∧ ObsDecay s g W L n

/-- Fields for the seed. -/
structure Candidate where
  L : ℝ
  c : ℝ
  scl : LogField
  g : Side → TenF
  s : Settings
  e : Settings

def Candidate.metric (p : Candidate) : Pair :=
  fun a => tensor (p.g a)

def HasDamping (f : Frozen) (g : TenF) (L : ℝ) : Prop :=
  ∃ n, Periodic n L ∧ COn 1 n (tube 1) ∧ ∀ x ∈ tube 1, f.Damped g n x

/-- Time-only. -/
def TimeOnly (v : ScalF) : Prop := ∀ x y : X 4, x 0 = y 0 → v x = v y

/-- Specifications on the working set W for an interior seed. -/
structure WorkSet (W : Set (X 4)) (L : ℝ) : Prop where
  radius : ∀ x ∈ W, rad x < 0.5
  periodic : Periodic (fun x => x ∈ W) L
  regular : W ⊆ closure (interior W)

/-- Interior conditions. Working property allowed on a different metric
agreeing on W, to facilitate plugging in Outer. Damping allowed conditional on
vanishing of the constraint, which will be proved using annular barriers. -/
structure InnerSeed (s : Settings) (g : TenF) (W : Set (X 4)) (L : ℝ) (J : ℕ) : Prop where
  periodic : s.Periodic L
  cap : s.cap = []
  f : s.f = 0
  reg : s.RegBase ⊤ (tube 1)
  channels : ∃ d > 0, s.Channels ⊤ (interior W ∩ {x | x 0 ∈ Ioo 0 L}) d
  ends : s.ScaleEnds 0 L
  time : ∀ c ∈ s.scale, TimeOnly c.act
  work : WorkSet W L
  inside : ∃ g₀, Working s g₀ W L J ∧ EqOn g g₀ W
  solved : ∀ x ∈ tube 1, (s.repeated 0 L).F g x = 0
  damp : (∀ x ∈ tube 1, (s.repeated 0 L).C g x = 0) →
    HasDamping ((s.repeated 0 L).freeze g) g L

/-- Exterior conditions. Use just the base settings; ignore channel lists. -/
structure ExtSeed (e : Settings) (g : TenF) (D : Set (X 4)) (L : ℝ) : Prop where
  periodic : e.Periodic L
  f : e.f = 0
  reg : e.RegBase ⊤ (tube 1)
  solved : ∀ x ∈ D ∩ tube 1, e.base.F g x = 0
  damp : HasDamping e.base g L

/-- Candidate for X: compatibility and scale reproduction, interior seed,
exterior seed on D. Does not include geometry (temporal cones etc.). -/
structure Candidate.Pass (p : Candidate) (M J : ℕ) (W D : Set (X 4)) : Prop where
  long : 2 ≤ p.L
  reg : ∀ a, COn (100 * M : ℕ) (p.g a) (tube 1)
  periodic : ∀ a, Periodic (p.g a) p.L
  compatible : Compatible p.s p.e
  scale : GoodScale ⊤ p.L p.c p.scl
  innerLog : EqOn (p.scl .inner) (p.s.actual (p.g .inner)) (tube 1 ∩ {x | x 0 ∈ Icc 0 p.L})
  extLog : p.e.ell = p.scl .outer
  inside : InnerSeed p.s (p.g .inner) W p.L J
  outside : ExtSeed p.e (p.g .outer) D p.L

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow
