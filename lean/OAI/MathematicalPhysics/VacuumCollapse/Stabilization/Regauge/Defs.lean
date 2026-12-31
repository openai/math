module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cable
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Eq
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabRegDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge

open Stabilization

/-!
# Exterior competitors modulo changes of coordinates

In IV, the actual expanding chamber extends through an overlap;
`exterior` here starts at the **inflow surface**. Competitors are
represented by fields of metric components in the IV chart
on metrics with spacelike slices (see EAlg.Shape),
with no gauge condition.

Fields include the extension across the inflow surface by the fixed
interior metric. We use representatives on the spatial torus which
outside the exterior agree with a *fixed extension* of the interior
(the reference field `u`). All fields under consideration can be so
represented: the closed exterior ball is strictly inside the spatial
fundamental cube and competitors are understood to be of class C^m
across the inflow surface as well. The fixed extension plays no
geometric role. `Iso m` on these representatives measures C^m
closeness; the echo makes this equivalent to measuring on a period
strip.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open Stabilization.Branching

open Set Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground

local notation "U" => Ground (Ten ℝ)

/-- Physical metric in expanding chamber coordinates. -/
def physical (q : U) (z : V 4) : Mat 4 4 :=
  Real.exp (2 * z 0) • met q z

/-- Closed exterior manifold, in E coordinates. -/
def exterior : Set (V 4) := {z | 0.130 ≤ radF (sp z)}

/-- Vacuum (no cosmological constant). -/
def Vacuum (q : U) : Prop := ∀ z ∈ exterior, Coord.ricci (physical q) z = 0

/-- C^m competitor exterior extending `u`, periodic under the given echo. -/
structure Candidate (m : ℕ) (P : ℝ) (u q : U) : Prop where
  profile : Profile m q
  periodic : Function.Periodic q P
  good : ∀ t x, Reduced.Good (q t x)
  inner : ∀ t x, x ∈ ballE 0.130 → q t x = u t x
  vacuum : Vacuum q

/-- Isometry, fixed on the interior side and respecting the echo.
Bijectivity, `det`, and C^m regularity for m ≥ 1 imply inverse
regularity; agreement with identity extends by continuity to the rim. -/
structure Matching (m : ℕ) (P : ℝ) (q q' : U) (f : V 4 → V 4) : Prop where
  bijective : Function.Bijective f
  cd : ContDiff ℝ m f
  det : ∀ z, (jacmat f z).det ≠ 0
  inner : ∀ z, sp z ∈ ballE 0.130 → f z = z
  exterior : BijOn f exterior exterior
  echo : ∀ z, f (z + tx P 0) = f z + tx P 0
  pullback : Coord.pullback f (physical q') = physical q

/-- Already in the reduction's gauge on the actual exterior. -/
def InGauge (e : Setup) (q : U) : Prop :=
  ∀ z ∈ exterior, ((e.expand 0).C q).uncurry z = 0

/-- Every C^m competitor in the indicated neighborhood is isometric
to one of `R`, by a C^(m+1) diffeomorphism. In gauge it belongs to `R` outright. -/
def Exhausts (m : ℕ) (P : ℝ) (u₀ : U) (δ : ℝ) (e : Setup) (u : U) (R : Set U) : Prop :=
  ∀ q, Candidate m P u q → Iso m univ (q - u₀) δ →
    ∃ q' ∈ R, (InGauge e q → q' = q) ∧ ∃ f, Matching (m+1) P q q' f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge
