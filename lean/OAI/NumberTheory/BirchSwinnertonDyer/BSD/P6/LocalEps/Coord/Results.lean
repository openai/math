module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CP.Criterion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Compact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Patch

/-!
# Vertical operators: compact criterion and boundary estimates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

variable (p : Nat.Primes)

namespace Coord
open Band Common Common.Hodge Filter

variable {p} {V : CRep ℚ_[p] (Gp p)} (c : Coord V)

theorem criterion [IsModuleTopology ℚ_[p] V] (hc : c.Integral)
    {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R]
    {w : R} (hw : ‖w‖ < 1) :
    CP.Criterion (c.phi (core_hi p)) (c.res (core_lo p)) (c.gal (gamma p))
      (c.v w (core p)) := by
  exact CY.criterion hc hw

theorem boundary [IsModuleTopology ℚ_[p] V] (hc : c.Integral) (η : ℝ) (hη : 1 < η) :
    ∀ᶠ n in atTop, ∀ (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K]
      [IsUltrametricDist K] (w : K), ‖w‖ = B.radX p d n →
      Function.Injective (c.v w (core p)) ∧ Function.Bijective (c.v w (pt Band.c)) ∧
      (∀ x, ‖x‖ ≤ η * ‖c.v w (pt Band.c) x‖) ∧
      (∀ x r, 0 < r → (∃ y, ‖Box.right p K (c.res (core_d p)) x - c.v w (pt d) y‖ ≤ r) →
        ∃ z, ‖x - c.v w (core p) z‖ ≤ η * r) := by
  exact CY.boundary hc η hη

end Coord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
