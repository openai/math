module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOptic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntBasic

/-!
# High frequency maximum estimates: hypotheses
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax

set_option autoImplicit false

open Filter Topology

abbrev Field (ι : Type) := X 4 → ι → ℝ

open Wave Set

variable {ι : Type}

/-- Closed domain in the cylinder with uniform horizontal cones. -/
structure Domain (D : Set (X 4)) : Prop where
  closed : IsClosed D
  sub : D ⊆ Cyl.tube 1
  cones : ∃ δ > 0, Aug.HCones D δ

/-- Outflow barrier. Defeq `Aug.Barrier` (so we can use its API). -/
def Barrier (D : Set (X 4)) (g : Mat 4) (x : X 4) : Prop :=
  ∃ f : X 4 → ℝ, DifferentiableAt ℝ f x ∧
    (∀ᶠ y in 𝓝[D] x, f y ≤ f x) ∧
    ∀ v, Timelike g dtCov v → 0 < fderiv ℝ f x v

def cross (D : Set (X 4)) (t : ℝ) : Set (X 3) := X.cons t ⁻¹' D

def past (D : Set (X 4)) (t : ℝ) : Set (X 4) := {x ∈ D | x 0 ≤ t}

/-- Vanishes through the indicated time. -/
def Quiet {E : Type} [Zero E] (D : Set (X 4)) (u : X 4 → E) (a : ℝ) : Prop :=
  ∀ x ∈ D, x 0 ≤ a → u x = 0

/-- Vanishes sufficiently far back. -/
def Retarded {E : Type} [Zero E] (D : Set (X 4)) (u : X 4 → E) : Prop :=
  ∃ a, Quiet D u a

def Ends {E : Type} [Zero E] (D : Set (X 4)) (u : X 4 → E) (b : ℝ) : Prop :=
  ∀ x ∈ D, b ≤ x 0 → u x = 0

variable [Fintype ι]

/-- A smooth wave with outflow. -/
structure Regular (D : Set (X 4)) (A : LinearEq ι) : Prop where
  domain : Domain D
  smooth : COn ⊤ A D
  good (x) : x ∈ D → (A x).p.Good
  barrier (x) : x ∈ frontier D → Barrier D (A x).p.metric x

/-- Classical inhomogeneous equation. -/
structure Solves (D : Set (X 4)) (A : LinearEq ι) (u f : Field ι) : Prop where
  smooth : COn ⊤ u D
  source : COn ⊤ f D
  eqn : EqOn (Fourth.Twin.single A u) f D

/-- Cauchy data supported on the slice in a ball of radius `r`. -/
def Small (D : Set (X 4)) (u : Field ι) (t r : ℝ) : Prop :=
  ∃ p : X 3, ∀ x ∈ D, x 0 = t → r < dist x.tail p → u x = 0 ∧ pd 0 u x = 0

/-- Spatial H^j on a slice. -/
def h {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set (X 4)) (j : ℕ) (f : X 4 → E) (t : ℝ) :=
  hNorm j (slice f t) (cross D t)

/-- State norm on a slice. -/
def y (D : Set (X 4)) (j : ℕ) (u : Field ι) (t : ℝ) :=
  h D j u t + h D (j-1) (pd 0 u) t

/-- Weighted domain. -/
def view (K : Scale) (D : ℋ (Set (X 4))) (γ : ℋ ℝ) : View K (X 4) :=
  (View.of K D).growth γ

/-- Every time translate has low-frequency limit somewhere on a single reference. -/
def Tracks (D : ℋ (Set (X 4))) (A : ℋ (LinearEq ι)) (R : LinearEq ι) : Prop :=
  ∀ τ : ℋ ℝ, ∃ r : ℝ, ∀ (x : ℋ (X 4)) (y : X 4),
    Ev (x ∈ D) → Cv (x + X.cons (r - τ) 0) y → CvJet 100 A x R y

/-- Low compact geometry and transport exponent strictly below γ at order j. -/
structure Stable [DecidableEq ι] (D : ℋ (Set (X 4))) (A : ℋ (LinearEq ι))
    (j : ℕ) (γ : ℋ ℝ) : Prop where
  reg : Ev (Regular D A)
  cones : ∃ δ > 0, Ev (Aug.HCones D δ)
  order : 10 ≤ j
  ref : ∃ (R : LinearEq ι) (γ₀ : ℝ), (∀ x ∈ Cyl.tube 1, (R x).p.Good) ∧
    Tracks D A R ∧ Cv γ γ₀ ∧ UpperRate R j γ₀

/-- Radius shrinks, and coefficient norm grows at most inversely.
Enables absorption of lower-order terms for a solution supported
in a ball of this radius on each slice. -/
structure Thin (D : ℋ (Set (X 4))) (A : ℋ (LinearEq ι)) (j : ℕ) (r : ℋ ℝ) : Prop where
  pos : Ev (0 < r)
  cv : Cv r 0
  bd (t : ℋ ℝ) : ordinary.Dom (r * h D (j-1) A t) 1

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax
