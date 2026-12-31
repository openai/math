module

public import OAI.NumberTheory.Langlands.LocalFieldDegree
public import OAI.NumberTheory.Langlands.PadicLocalField
public import OAI.NumberTheory.Langlands.Cp.SenBasic
public import Mathlib.Topology.Instances.Matrix

/-!
# Sen's finite inertia criterion

A ℚp representation trivialized over Cp has finite inertia image.
Matrix formulation.
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.Sen

open NumberTheory.Langlands

open Filter Topology

class InertiaAPI : Prop where
  criterion {p : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d]
      {H : Subgroup (Gp p)} (ho : IsOpen (H : Set (Gp p)))
      (ρ : H →* Matrix d d ℚ_[p])
      {B : Matrix d d (Cp p)} (hu : IsUnit B)
      (hB : ∀ g, (ρ g).map (algebraMap _ (Cp p)) * (g • B) = B) :
    Continuous ρ ∧
    (ρ '' {g | (g : Gp p) ∈ AbsGal.inertia ℚ_[p]}).Finite ∧
    ∀ᶠ g : H in 𝓝 1, (g : Gp p) ∈ AbsGal.inertia ℚ_[p] → ρ g = 1

end OAI.ArithmeticGeometry.Langlands.Sen
