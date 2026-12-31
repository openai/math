module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDynamics

/-!
# Cone tests along a ray, at a vertex, on a tube (V B2–3)

`CenterCones` is our central cone hypothesis (alongside
`BiAttractor`, i.e. metric, periodicity, horizon and dynamics).
It expresses the finite tests of B3 **with the criteria at late times
already propagated**. It holds in a whole tube by openness; we prove
this simultaneously with stability under corrected comparisons.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Set Ray

variable (g : Pair) (h : Side → Horizon)

/-- Infrastructure for cone tests: both horizon attractors and metric
overlap. No radial certificate needed. -/
structure BiAttractor : Prop where
  good : Good 10 g
  period : ∃ L > (0 : ℝ), ∀ s : Side, Periodic (g s) L ∧ Periodic (h s) L
  attractor : ∀ s, IsAttractor 0 s (g s) (h s)

/-- Past asymptotic label in interior. -/
abbrev pastLabel : ℝ → Phase 3 → X 3 :=
  label .inner (g .inner) (h .inner)

/-- Same in exterior, pulled back to emitting interior slice. -/
def futureLabel (u : ℝ) (z : Phase 3) : X 3 :=
  label .outer (g .outer) (h .outer) (birth g u z) (newborn g u z)

/-- Sky derivative to past asymptotic label has full rank. -/
def PastRank (u : ℝ) (z : Phase 3) : Prop :=
  SkyRank (fun q => pastLabel g h u (z.1, q)) z.2

/-- Tests per launching momentum:
through-ray validity; avoidance of starting position again / outer axis;
sky rank to position and asymptotic labels; also past-label rank at
the inner horizon crossing. -/
structure RayPass (u : ℝ) (z : Phase 3) : Prop where
  exits : Exits g u z
  inner (t) : t ≤ endTime g u z → t ≠ u → (through g .inner u t z).1 ≠ z.1
  outer (t) : birth g u z ≤ t → (through g .outer u t z).1 ≠ 0
  rank (l : Leg) (t) : t ∈ l.times g u z → l.Away u t →
    SkyRank (fun q => (through g l.side u t (z.1, q)).1) z.2
  past : PastRank g h u z
  future : SkyRank (fun q => futureLabel g h u (z.1, q)) z.2
  vertical (t) : t ∈ Icc u (endTime g u z) →
    gap (h .inner) (event t (through g .inner u t z)) = 0 →
    PastRank g h t (through g .inner u t z)

structure ConePass (x : X 4) : Prop where
  inside : gap (h .inner) x < 0
  time : Timelike (g .inner x) dtCov (X.cons 1 0)
  ray : ∀ p ≠ 0, RayPass g h (x 0) (X.tail x, p)

def CenterCones : Prop :=
  ∀ u, ConePass g h (X.cons u 0)

/-- Eligible tube, bundled with ambient hypotheses for convenience. -/
structure ConeTube (g : Pair) (h : Side → Horizon) (R : ℝ) : Prop
    extends BiAttractor g h where
  pass : ∀ x ∈ tube R, ConePass g h x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
