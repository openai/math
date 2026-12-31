module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDefs

/-!
# Horizon dynamics (V B2–3)

Here forward means in the attracting direction as determined by the
cylinder side; see `Defs`. We use a direct uniform attraction condition
`Attracts` rather than the trapped-ray formulation. `Bunched` is in terms
of tangent growth and frequency gain, not directly normal contraction;
the latter follows by the contact argument.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Ray

/-- A regular metric on one cylinder; with the rim spacelike and inflow in
the direction given by `sign`. -/
structure GoodSide (k : ℕ∞) (s : Side) (g : GField) : Prop where
  good : ∀ x ∈ tube 1, GoodAt k g x
  rim (x v : X 4) : rad x = 1 → Future (g x) dtCov v → v 0 = 1 →
    s.sign * (fderiv ℝ rad x v) < 0

/-- The (normalized) direction lift as a set. -/
def horSet (s : Side) (h : Horizon) : Set (ℝ × Phase 3) :=
  {p | ∃ θ ∈ shell 3, p.2 = horLift s h p.1 θ}

/-- Long ray segments uniformly approach the generator lift. -/
def Attracts (s : Side) (g : GField) (h : Horizon) : Prop :=
  ∀ ε > (0 : ℝ), ∃ T > (0 : ℝ), ∀ (a b : ℝ) (z : Phase 3),
    T < s.sign * (b-a) → Segment g a b z (tube 1) →
    ∃ θ ∈ shell 3, dist (dflow g a b z) (horLift s h b θ) < ε

/-- Strict lower frequency growth rate on generators. -/
def HorGain (s : Side) (g : GField) (h : Horizon) (r : ℝ) : Prop :=
  ∃ r' > r, ∃ C : ℝ, ∀ a b : ℝ, 0 ≤ s.sign * (b-a) → ∀ θ ∈ shell 3,
    r' * |b-a| - C ≤ Real.log (factor g a b (horLift s h a θ))

def bunch (k : ℕ) : ℝ := 4 * ((k : ℝ) + 25)

/-- Normal contraction dominates tangent growth. -/
def Bunched (k : ℕ) (s : Side) (g : GField) (h : Horizon) : Prop :=
  ∃ μ > (0 : ℝ), HorGrowth s g h μ ∧ HorGain s g h (bunch k * μ)

/-- A bunched global attractor in one cylinder. `k` controls potential high
regularity through bunching (use 0 for labels); we keep actual regularity
above 10 as a separate hypothesis where needed. -/
structure IsAttractor (k : ℕ) (s : Side) (g : GField) (h : Horizon) : Prop where
  good : GoodSide 10 s g
  horizon : IsHorizon 10 s g Set.univ h
  period : ∃ L > (0 : ℝ), Periodic g L ∧ Periodic h L
  attracts : Attracts s g h
  bunched : Bunched k s g h

/-- The asymptotic generator label: the angular position on the horizon at
time zero labeling this ray. Domain: time arbitrary, positions in the
closed ball, momenta nonzero. -/
def label (s : Side) (g : GField) (h : Horizon) (t : ℝ) (z : Phase 3) : X 3 :=
  Filter.limUnder Filter.atTop fun τ : ℝ =>
    let u := s.sign * τ
    horFlow s g h u 0 (dflow g t u z).1

/-- The fast stable plane, including radial momentum since we work with
ambient derivatives. -/
def fast (s : Side) (g : GField) (h : Horizon) (t : ℝ) (z : Phase 3) :
    Submodule ℝ (Phase 3) :=
  (fderiv ℝ (label s g h t) z).toLinearMap.ker

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
