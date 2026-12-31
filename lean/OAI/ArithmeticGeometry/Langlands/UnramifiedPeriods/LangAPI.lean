module

public import OAI.NumberTheory.Langlands.PadicLocalField
public import OAI.NumberTheory.Langlands.PeriodRings
public import OAI.NumberTheory.Langlands.LocalFieldDegree
public import Mathlib.Topology.Instances.Matrix

public section

set_option autoImplicit false

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

class UnramifiedPeriods [PeriodRings] : Prop where
  exists_matrix {p : ℕ} [Fact p.Prime]
      {H : Subgroup (Gp p)} (ho : IsOpen (H : Set (Gp p)))
      {ι : Type} [Fintype ι] [DecidableEq ι]
      (ρ : H →* Matrix ι ι ℚ_[p]) (hc : Continuous ρ)
      (hi : ∀ g : H, g.val ∈ AbsGal.inertia ℚ_[p] → ρ g = 1) :
      ∃ P : Matrix ι ι (BCris p), IsUnit P ∧
        ∀ g : H, (ρ g).map (algebraMap _ _) * P.map (g.val • ·) = P

end OAI.ArithmeticGeometry.Langlands
