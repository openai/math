module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plane.DLattice
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Drive
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! Input for the dynamics upstairs.

A trap in the plane. In the geometric construction we're on the lift
of a region of the torus avoiding four holes. Thus we formulate trapping
estimates with a certain (small) local radius. Only the reference dynamics
needs a bound on the Lipschitz constant of the derivative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plane

set_option autoImplicit false

noncomputable section
@[expose] public section

open Set

section
local notation "J" => Icc (0 : ℝ) 1

/-- The vertical lane along `f` (from height offset `l` to `r`, with
δ horizontal clearance) lies in `S`. -/
def Lane (S : Set Pt) (δ : ℝ) (f : ℝ → Pt) (l r : ℝ) : Prop :=
  ∀ t ∈ J, ∀ p : Pt, |p.1 - (f t).1| ≤ δ → p.2 - (f t).2 ∈ Icc l r → p ∈ S

/-- Narrow sub-arcs have a clear lane above or below, both if the digit is
near an endpoint. Used to get specification across holes in the trap. -/
def HasLanes (S : Set Pt) : Prop :=
  ∀ δ ∈ Icc (0 : ℝ) (1/1000), ∀ i ∈ Icc (0 : ℝ) 1001, ∀ f : ℝ → Pt,
    ContinuousOn f J →
    MonotoneOn (fun t => (f t).1) J →
    (∀ t ∈ J, ∀ u ∈ J, |(f t).1 - (f u).1| ≤ 1/100) →
    MapsTo f J (marker (i+50)) →
    (∀ t ∈ J, Metric.closedBall (f t) δ ⊆ S) →
    Lane S δ f (-17) 17 ∨
      (i ∈ Icc 10 990 ∧ (Lane S δ f 0 17 ∨ Lane S δ f (-17) 0))

end

/-- The trapping region. The two boxes are the high- and low-cost
corridors. The dynamics, including its frequency, need not be specified
in this interface. -/
structure Trap where
  S : Set Pt
  δ : ℝ
  pos : 0 < δ
  small : δ ≤ 1/1000
  openS : IsOpen S
  lanes : HasLanes S
  marker₁ : marker 50 ⊆ S
  marker₂ : marker 150 ⊆ S
  translate : ∀ {z p}, z ∈ S → Lattice p → z + p ∈ S

def Trap.Inside (τ : Trap) (p : Pt) : Prop := Metric.closedBall p τ.δ ⊆ τ.S

structure Fits (τ : Trap) (s : Turn Pt) : Prop where
  maps : ∀ p ∈ τ.S, τ.Inside (s.go p)
  horiz : ∀ p ∈ τ.S, |(s.go p).1 - beta * p.1| ≤ τ.δ / 100
  vert : ∀ p ∈ τ.S, |(s.go p).2 - r * p.2| ≤ 1/10
  diff : ∀ p ∈ τ.S, DifferentiableAt ℝ s.go p
  slopes : ∀ p ∈ τ.S, ‖fderiv ℝ s.go p - A‖ ≤ 1/10

structure ModelTurn (τ : Trap) (s : Turn Pt) (C : ℝ) : Prop
    extends Fits τ s where
  translate : ∀ z ∈ τ.S, ∀ p, Lattice p →
    s.go (z + p) = s.go z + A p ∧ s.cost (z + p) = s.cost z
  lip : ∀ p ∈ τ.S, ∀ q ∈ τ.S, ‖fderiv ℝ s.go p - fderiv ℝ s.go q‖ ≤ C * dist p q
  cost_lip : ∀ p ∈ τ.S, ∀ q ∈ τ.S, |s.cost p - s.cost q| ≤ C * dist p q
  cost_bound : ∀ p ∈ τ.S, |s.cost p| ≤ C
  gap : ∀ p ∈ marker 50, ∀ q ∈ marker 150, 1/2 ≤ s.cost q - s.cost p

/-- There is uniform control of this kind on the reference turns (we assume
periodicity separately). -/
def Model (τ : Trap) (d : Drive Pt) : Prop :=
  ∃ C, 1 ≤ C ∧ ∀ n, ModelTurn τ (d n) C

structure CloseTurn (τ : Trap) (actual model : Turn Pt) (error : ℝ) : Prop
    extends Fits τ actual where
  near : ∀ p ∈ τ.S, dist (actual.go p) (model.go p) ≤ min error (τ.δ / 50)
  jet : ∀ p ∈ τ.S, ‖fderiv ℝ actual.go p - fderiv ℝ model.go p‖ ≤ error
  cost : ∀ p ∈ τ.S, |actual.cost p - model.cost p| ≤ error

/-- Summable actual/model errors in the trap. `offset` allows the reference to start part-way through
its period. -/
def Close (τ : Trap) (actual model : Drive Pt) (offset : ℕ) : Prop :=
  ∃ error : ℕ → ℝ, Summable error ∧
    ∀ n, CloseTurn τ (actual n) (model (offset + n)) (error n)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plane
