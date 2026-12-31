module

public import OAI.NumberTheory.Langlands.FRep
public import OAI.NumberTheory.Langlands.FRep.Trivialized

/-! Local semistable extension theorem interface, before p-adic monodromy. -/

public section

set_option autoImplicit false

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

/-- For an open subgroup of the Galois group of ℚp and a potentially semistable
ℚp-representation, a local degree-one class trivialized over BdR
is already trivialized over Bst. -/
class SemistableExtension [PeriodRings] : Prop where
  trivialized_le
    {p : ℕ} [Fact p.Prime]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (i : G →* Gp p) (ci : Continuous i) (inj : Function.Injective i)
    (op : IsOpen (i.range : Set (Gp p)))
    {X : FRep ℚ_[p] G} (hX : X.IsContinuous) (hst : X.PotStAdmissible i) :
    X.trivialized (BdR.rep i) 1 ≤ X.trivialized (BSt.rep i) 1

end OAI.ArithmeticGeometry.Langlands
