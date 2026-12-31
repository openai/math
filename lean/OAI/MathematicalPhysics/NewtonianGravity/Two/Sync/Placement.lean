module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Tests

/-!
# Placing a machine in a single chart: interface

We can lay out **all** the phases and patches of a finite machine in
a single gate test (see U). If implemented by an analytic symplectic
map with high accuracy, this provides all the root through versions
needed for reproduction (`Renewal.Root`).

Used in D (planar machine embedded in the gate from U before applying F)
and for the final return theorem (machine embedded in the gate from D).
The reserved sending and receiving boxes align with the gate boxes.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Sync

open Renewal Symp Set Filter Metric
open scoped Topology

variable {d : ℕ}

/-- A single gate test supporting a whole machine.
The machine coordinates are laid out by translations. -/
structure Placement (m : Machine d) where
  test : GateTest d
  index : m.Edge → test.ι
  tag : m.Phase → PC d
  bound : ℝ

namespace Placement

variable {m : Machine d} (p : Placement m)

def shift (a : m.Phase) : PC d ≃ PC d :=
  Equiv.addRight (p.tag a)

theorem shift_apply (a : m.Phase) (z : PC d) : p.shift a z = z + p.tag a := rfl

/-- Slightly enlarged edge domain in the test. -/
def wide (e : m.Edge) : Set (PC d) :=
  p.test.K (p.index e)

/-- A sufficiently good match in a chart. Regularity is needed only near
the placed edge domains. -/
structure Fits (f : PC d → PC d) (k : ℕ) (ε : ℝ) : Prop where
  match_gate : p.test.Matches (k+1) ε f
  analytic (i : p.test.ι) (x : PC d) :
    x ∈ p.test.K i → AnalyticAt ℝ f (p.test.g i x)
  preserves (i : p.test.ι) (x : PC d) :
    x ∈ p.test.K i →
      ∀ᶠ y in 𝓝 (p.test.g i x), Preserves (std d) (std d) (fderiv ℝ f y)

/-- A root table from such a match; the right-error permutation
is only determined locally. -/
structure From (f : PC d → PC d) (T : Table m) : Prop where
  act : ∀ e x, x ∈ p.wide e → f (p.shift e.src x) = p.shift e.tgt (T.act e x)
  cover : ∀ e, MapsTo (T e).symm e.K (interior (p.wide e))

/-- Root regularity and bounds from a good match. -/
structure Works (k : ℕ) (η ε C : ℝ) : Prop where
  root {f : PC d → PC d} :
    p.Fits f k ε → ∃ T : Table m, p.From f T ∧ Root T k η
  compare {f g : PC d → PC d} {T U : Table m} {δ : ℝ} :
    p.Fits f k ε → p.Fits g k ε → p.From f T → p.From g U → 0 < δ →
    (∀ i x, x ∈ p.test.K i → CBound k (f - g) (p.test.g i x) δ) →
    T.Close U k (C * δ)
  family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      {F : P → PC d → PC d} {u : P} :
    p.test.Matches (k+1) ε (F u) →
    (∀ i x, x ∈ p.test.K i → AnalyticAt ℝ (Function.uncurry F) (u, p.test.g i x)) →
    (∀ i x, x ∈ p.test.K i → ∀ᶠ z in 𝓝 (u, p.test.g i x),
      Preserves (std d) (std d) (fderiv ℝ (F z.1) z.2)) →
    ∃ T : P → Table m, RootFamily T u k η ∧
      ∀ᶠ v in 𝓝 u, p.From (F v) (T v) ∧ Root (T v) k η

/-- Specification with access boxes (at the gate phase and the next one). -/
structure Valid (q : Request d) : Prop where
  pos : 0 < p.bound
  dyadic : ∀ a, DyadPoint (p.tag a)
  maps : ∀ a, MapsTo (p.shift a) m.disk (ball 0 p.bound)
  disjoint : Pairwise (fun a b => Disjoint (p.shift a '' m.disk) (p.shift b '' m.disk))
  index : Function.Bijective p.index
  src : ∀ e, p.test.g (p.index e) = p.shift e.src
  tgt : ∀ e, p.test.h (p.index e) = p.shift e.tgt ∘ e.G
  wide : ∀ e, e.K ⊆ interior (p.wide e)
  disk : ∀ e, p.wide e ⊆ ball 0 m.radius
  D : p.test.D = closedBall 0 q.radius
  A : p.test.A = closedBall 0 q.radius
  box : ∀ b, p.test.box b = p.shift (m.port b)
  works : ∀ (k : ℕ) (η : ℝ), 0 < η → ∃ ε > 0, ∃ C > 0, p.Works k η ε C

end Placement

/-- Placement theorem. -/
def CanPlace : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {m : Machine d} {q : Request d}, q.Valid → m.Enlarges q →
    ∃ p : Placement m, p.Valid q

end OAI.MathematicalPhysics.NewtonianGravity.Two.Sync
