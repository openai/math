module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Fit

/-!
# Solving from approximate exteriors

Perturbative evolution around a trial on a wide, but shrinking, time
slab (ADS exit launch theorem, constraint correction; SB ADg).

The trial metric is close to empty space throughout the ball. For example
one can cut off to empty space around the center. No field equation or
constraint is needed there. In the construction the trial can be viewed
as having a matter source, while the output is vacuum in the required
region.

* `MatterExtend` (long evolution): if the trial is already vacuum in
  the exterior, obtain a solution through macroscopic times. This will
  be used as an ahead background in propagation to the wall.
* `MatterShort`: solve on a shorter slab to get genuine launches.
  Here even on the exterior the trial need *not* be vacuum. It suffices
  to have compatibility at the wall to all orders, and vacuum constraints
  on the launching slice. If the trial **is** vacuum in part of the slab
  we can preserve it there according to finite propagation speed (here
  formulated in terms of radial boxes).

As in other launch statements metrics are compact and wall data
normalized (on tangents).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Canvas Ultra Years
open scoped ContDiff Real Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-- Radius. -/
abbrev χ (p : V 4) : ℝ := rad (sp p)

/-- Jets of the vacuum residual vanish at the wall. -/
def Compatible (g : Tensor) (p : V 4) : Prop :=
  χ p = π / 2 → ∀ k, jnorm k (Q g) p = 0

/-- Vacuum constraints, tested using Q. -/
def OnShell (g : Tensor) (p : V 4) : Prop :=
  Q g p *ᵥ (g p)⁻¹.col 0 = 0

variable [Request] [Design]

section
variable [Moment]

/-- Time center and region for long evolution. -/
def epoch : ℝ := 1.7 * r0

def era (T : ℝ) : Set (V 4) :=
  {p | |p 0 - epoch| ≤ T ∧ χ p ≤ π / 2}

/-- For short evolution: where output is required. -/
def catchment : Set (V 4) :=
  {p | p ∈ slab (10 * r0) ∧ rim - 0.002 * r1 + 2 * |p 0 - r0| ≤ χ p}

/-- Agreement criterion: residual vanishes in a radial box. -/
def Aired (g : Tensor) (p : V 4) : Prop :=
  ∃ t : ℝ, |p 0 - r0| < t ∧ ∀ q ∈ slab t, |χ q - χ p| ≤ 2 * t → Q g q = 0

end

variable [Scene]

structure LongTrial (g : Hy Tensor) : Prop where
  regular : Ev (∀ p ∈ era (6 * r0), Basic 1 ∞ g p ∧ Normalized g p)
  valid : Ev (∀ p ∈ era (6 * r0), r0 ≤ χ p → Valid 1 ∞ g p)
  close {p : Hy (V 4)} : Ev (p ∈ era (6 * r0)) →
    AllJetAt .base (M ^ (0.12 : ℝ)) (g - emptyMetric) p

structure LongAnswer (g w : Hy Tensor) : Prop where
  regular : Ev (∀ p ∈ era 2, Basic 1 ∞ w p ∧ Normalized w p)
  valid : Ev (∀ p ∈ era 2, r0 + (1 + r0^2) * |p 0 - epoch| ≤ χ p → Valid 1 ∞ w p)
  agree : Ev (∀ p ∈ era (3 * r0), w p = g p)
  close {p : Hy (V 4)} : Ev (p ∈ era 2) →
    AllJetAt .base (M ^ (0.05 : ℝ)) (w - emptyMetric) p

class MatterExtend where
  extend : Hy (Tensor → Tensor)
  answer {g : Hy Tensor} (hg : LongTrial g) : LongAnswer g (extend g)
  twin {g g' : Hy Tensor} (hg : LongTrial g) (hg' : LongTrial g')
      (he : ∀ p : Hy (V 4), Ev (p ∈ era (6 * r0)) → AllJetAt bM m (g - g') p)
      {p : Hy (V 4)} (hp : Ev (p ∈ era 2)) :
    AllJetAt bM m (extend g - extend g') p

section
variable [Dial]

structure ShortTrial (g : Hy Batch) : Prop where
  regular : Ev (∀ q ∈ controlSet, ∀ p ∈ slab (24 * r0),
    Basic 1 ∞ (g q) p ∧ Normalized (g q) p ∧ Compatible (g q) p)
  constraint : Ev (∀ q ∈ controlSet, ∀ p ∈ slab 0,
    rim - 0.004 * r1 ≤ χ p → OnShell (g q) p)
  varies : Ev (Varies (slab (24 * r0)) g)
  close {q : Hy Control} {p : Hy (V 4)} :
    Ev (q ∈ controlSet ∧ p ∈ slab (24 * r0)) →
      AllJetAt .base (M ^ (0.12 : ℝ)) (g q - emptyMetric) p
  error {q : Hy Control} {p : Hy (V 4)} :
    Ev (q ∈ controlSet ∧ p ∈ slab (24 * r0) ∧ rim - 0.005 * r1 ≤ χ p) →
      AllJetAt b1 (slack q) (Q (g q)) p

structure ShortAnswer (g w : Hy Batch) : Prop where
  valid : Ev (∀ q ∈ controlSet, ∀ p ∈ catchment,
    Valid 1 ∞ (w q) p ∧ Normalized (w q) p)
  agree : Ev (∀ q ∈ controlSet, ∀ p ∈ catchment, Aired (g q) p → w q p = g q p)
  varies : Ev (Varies catchment w)
  cost {q : Hy Control} {p : Hy (V 4)} :
    Ev (q ∈ controlSet ∧ p ∈ catchment) → AllJetAt b1 (slack q) (w q - g q) p

class MatterShort : Prop where
  repair {g : Hy Batch} (hg : ShortTrial g) :
    ∃ w, ShortAnswer g w

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC
