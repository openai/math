module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Geo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GeometryPoint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GeoFull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Relation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

/-- Infinitely many low points. -/
theorem IsGeom.low {P : Pencil} (h : P.IsGeom) :
    Set.Infinite {x | P.Regular x ∧ P.ht x = 0} := by
  choose z hz using fun n : ℕ ↦ HasEnoughRootsOfUnity.exists_primitiveRoot Qbar (n+1)
  choose x hx using fun n ↦ P.affineFiber_nonempty (z n)
  have inj : Function.Injective x := by
    intro i j e
    have eq : z i = z j := by rw [← (hx i).2,e,(hx j).2]
    exact Nat.succ.inj ((hz i).unique (by rw [eq]; exact hz j))
  refine ((Set.infinite_range_of_injective inj).sdiff h.isFull.irregular).mono ?_
  rintro _ ⟨⟨i,rfl⟩,hi⟩
  exact ⟨not_not.mp hi, by rw [ht,(hx i).2,
    hgt_eq_zero_of_pow_eq_one (Nat.succ_ne_zero _) (hz i).pow_eq_one,zero_div]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
