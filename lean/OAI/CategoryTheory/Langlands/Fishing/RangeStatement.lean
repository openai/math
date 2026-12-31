module

public import OAI.NumberTheory.Langlands.WireLabel
public import OAI.NumberTheory.Langlands.Meter.Read
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Range splitting
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Fishing

open NumberTheory.Langlands

open scoped Ac

open WireSys Filter Topology

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}

open Meter MeasureTheory Set

variable {G : Type} [Group G] [MeasurableSpace G]

/-- Joint multiplication equation between labels. -/
def Equation {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α] (a b c : Meter α G) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (m : Meter α Ω) (f g h : Ω → G),
    m.Read a f ∧ m.Read b g ∧ m.Read c h ∧ ∀ᵐ w ∂m.measure, f w * g w = h w

def Triangle (e : S.Label (X ⊗ₒ X) G) : Prop :=
  Equation (e.cyl12 X) (e.lcyl X) (e.cyl13 X)

/-- e(x,y) = u(x) u(y)⁻¹. -/
def Resolved (e : S.Label (X ⊗ₒ X) G) (u : S.Label X G) : Prop :=
  Equation e (u.lcyl X) (u.cyl X)

/-- fc:rec:split. -/
def Solved (S : WireSys C) (X : C) : Prop :=
  0 < S.mass X →
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
      (e : S.Label (X ⊗ₒ X) G), Triangle e →
      ∀ (K : Set G), IsCompact K → (∀ᵐ g ∂e.measure, g ∈ K) →
      (∃ u, Resolved e u ∧ ∀ᵐ g ∂u.measure, g ∈ K) ∧
      ∀ u v, Resolved e u → Resolved e v →
        ∀ (L M : Set G), IsCompact L → IsCompact M →
        (∀ᵐ g ∂u.measure, g ∈ L) → (∀ᵐ g ∂v.measure, g ∈ M) →
        ∃ a : G, u.Read v (· * a)

end OAI.CategoryTheory.Langlands.Fishing
