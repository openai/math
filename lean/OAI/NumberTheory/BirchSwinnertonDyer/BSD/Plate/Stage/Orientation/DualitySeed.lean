module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Pairing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DualityProof
public import Mathlib.Algebra.Module.Injective

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation

variable {X : Type} [TopologicalSpace X] {A : Stage X}

/-- Poincaré duality with injective target, algebraic dual flavor.
Betti cohomology in M is dual (valued in M) to compactly supported
cohomology in R. No finiteness assumptions. -/
theorem duality_injective (o : A.Orientation) {n : ℕ}
    (h : ∀ x, A.dim x = n)
    (R M : Type) [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Injective R M] :
    Function.Bijective (o.pdOver R M).flip := by
  exact duality_impl o R M h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation
