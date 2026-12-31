module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Book
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Gates

/-!
# Reserve exponents for stability

The finite-dimensional slow dynamics for each fixed cluster of the ideal
primary chart only uses dimensions controlled by the size of the book.
Reserve powers to allow e.g. adjugate estimates in those dimensions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false

public section

open scoped DesignGate
open WGeo

class SmallBook [Request] [Design] [Book] : Prop where
  size : book.n ≤ c 10

@[design_gate]
theorem smallBook [Request] [Book] : DesignGate SmallBook :=
  (DesignGate.gap (p := 9) (q := 10) (by decide) (by decide) (by decide) Book.n).mono
    fun h => ⟨h⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
