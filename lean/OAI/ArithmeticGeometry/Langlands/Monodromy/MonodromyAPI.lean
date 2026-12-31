module

public import OAI.NumberTheory.Langlands.FRep

/-!
# p-adic monodromy theorem API

De Rham implies potentially semistable, following the period-ring
conventions of this project.
-/

public section

set_option autoImplicit false

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

/-- p-adic monodromy theorem for ℚp-coefficients. We don't need to
assume continuity of the representation. -/
class Monodromy [PeriodRings] : Prop where
  pot_st {p : ℕ} [Fact p.Prime]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (π : G →* Gp p) (hπ : Continuous π) (inj : Function.Injective π)
    (op : IsOpen (π.range : Set (Gp p)))
    (X : FRep ℚ_[p] G) (h : X.DRAdmissible π) :
    X.PotStAdmissible π

end OAI.ArithmeticGeometry.Langlands
