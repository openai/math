module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Boundary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyOutflow

/-!
# Torus propagation at high frequency: setup

Two steps:
* Extend from horizontal cone domain to full spatial torus.
* Estimate there on bounded time intervals by projected para evolution;
  use real Sobolev orders, assuming outflow and low bounds on coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax

set_option autoImplicit false

open Wave Set

variable {ι : Type}

abbrev Cover := Torus.ConeCover 3

def through (D : Set (X 4)) (I : Set ℝ) : Set (X 4) := {x ∈ D | x 0 ∈ I}

/-- Project at a slice to kill states zero on the cross-section. -/
def projects (c : Cover) (D : Set (X 4)) (t : ℝ) : State ι → State ι :=
  Boundary.out.proj c (cross D t)

variable [Fintype ι]

/-- Fourier state. -/
def state (u : Field ι) (t : ℝ) : State ι :=
  ofRealFields (slice u t) (slice (pd 0 u) t)

/-- Projected para evolution. -/
def block (c : Cover) (D : Set (X 4)) (A : LinearEq ι) (t s : ℝ) (x : State ι) : State ι :=
  projects c D t (A.U (.para c 0) t s x)

/-- Block propagation defect. -/
def defect (c : Cover) (D : Set (X 4)) (A : LinearEq ι) (t s : ℝ) (u : Field ι) : State ι :=
  projects c D t (state u t) - block c D A t s (projects c D s (state u s))

/-- Para source. -/
def forcing (c : Cover) (A : LinearEq ι) (t : ℝ) (u : Field ι) : State ι :=
  state (pd 0 u) t - A.gen (.para c 0) t (state u t)

/-- High pass on the scale. -/
def hi (R : ℝ) (x : State ι) : State ι :=
  x - (Y ι).cut R x

/-- Sufficient ordinary coefficient bounds on D through I for making
an extension. -/
structure BareAt (D : Set (X 4)) (I : Set ℝ) (A : LinearEq ι) (M : ℝ) : Prop where
  closed : IsClosed I
  lower : IsLowerSet I
  domain : Domain D
  smooth : COn 100 A (through D I)
  good (x) : x ∈ through D I → (A x).p.Good
  quad (x) : x ∈ through D I → ∀ ξ, ‖ξ‖ ^ 2 ≤ M * (A x).p.quad ξ
  bd (x) : x ∈ through D I → ∀ w : List (Fin 4), w.length ≤ 100 →
    ‖pds w A x‖ ≤ M
  barrier (x) : x ∈ frontier D → x 0 ∈ I → Barrier D (A x).p.metric x

/-- Setup with extension already provided; evolution on full spatial
torus. -/
structure ReadyAt (c : Cover) (D : Set (X 4)) (I : Set ℝ) (A : LinearEq ι) (M : ℝ) : Prop where
  domain : Domain D
  valid (t) : c.Valid (cross D t)
  out : Outflow A.wp I (cross D)
  low : A.Low univ M
  smooth : COn 100 A univ
  bd (x) (w : List (Fin 4)) : w.length ≤ 100 → ‖pds w A x‖ ≤ M

/-- Setup with extension, uniform along coefficient sequence.
Notably the cover can be taken fixed (`build`). -/
def Ready (c : Cover) (D : ℋ (Set (X 4))) (I : ℋ (Set ℝ)) (A : ℋ (LinearEq ι)) : Prop :=
  ∃ M : ℝ, Ev (ReadyAt c D I A M)

/-- Reference tracking as in `Tracks`, with fewer derivatives required
and only through I. -/
def TracksThrough (D : ℋ (Set (X 4))) (I : ℋ (Set ℝ)) (A : ℋ (LinearEq ι)) (R : LinearEq ι) : Prop :=
  ∀ τ : ℋ ℝ, Ev (τ ∈ I) → ∃ r : ℝ, ∀ (x : ℋ (X 4)) (y : X 4),
    Ev (x ∈ through D I) → Cv (x + X.cons (r - τ) 0) y → CvJet 2 A x R y

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax
