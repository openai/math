module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.Colophon.Low
public import OAI.NumberTheory.Langlands.DiscriminantBound
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.GridFare

/-! The summed grid estimate, using the per-cell estimate from P2. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets
open FundamentalCurve.Comp DyadRoot
noncomputable section

public theorem budget [Arith.HaveCanSpec] [PNT.DiscBound] : ExactGeometry where
  exactness _ h := Colophon.exactness h
  extra _ h := Colophon.extra h
  costs {B} _ {L} J h := {
    vanish := Colophon.vanish h
    site := Colophon.site h
    grid_sum a I s n := by
      let Y : Yard B L := ⟨J,h,(Colophon.valid h a).places⟩
      intro k
      let : Fintype (grid n) := Fintype.ofFinite _
      have hw : I.mass ≤ 2*I.age := by
        rw [Box.mass,mul_comm 2]
        exact mul_le_mul_of_nonneg_left (I.band.short.trans
          ((h.tape a).short.trans (by norm_num))) I.pos.le
      let u := rent I.band I.age (∑ i ∈ s, a i / k) n
      rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul]
      change _ ≤ (Y.slot a I I.mass).rank * u
      refine (Finset.sum_le_sum (g := fun _ =>
        (Y.slot a I I.mass).rank * u / k ^ s.card) ?_).trans ?_
      · intro g _
        refine (Y.bill_grid a I I.mass n s (gridMark s n g) ?_ le_rfl hw).bound
        intro i hi
        exact ⟨g ⟨i,hi⟩, by rw [gridMark, dite_eq_left hi]; rfl⟩
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
          ← Nat.card_eq_fintype_card, card_grid, Fintype.card_coe]
        push_cast
        apply le_of_eq
        exact mul_div_cancel₀ _ (by positivity)
  }

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets
