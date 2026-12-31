module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.WidthAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.OfferAPI.OfferAPI
import OAI.NumberTheory.Langlands.PlaceTower.Enlarge

/-!
# Paired restriction at one width and the spectral result

Wiring in two directions. The early result needs only a medium paired
machine at a single frame, width and multiplicity, per tower. The upgrade
then gives full exact pricing on any machine with paired supply.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T} {B : Base}

theorem Machine.Offer.supplied [B.R.Coherent] [B.R.Complete]
    (h : M.Offer B) : M.Supplied B := by
  intro k m W hm hw
  obtain ⟨_,_,h⟩ := h.scalar k m W hm hw _ one_pos
  exact ⟨_,_,h.neutral,h.admits,h.resonant k⟩

theorem Machine.Offer.upgrade [B.Valid] [WidthTheory]
    (h : M.Offer B) : M.Full ∧ M.Invoiced :=
  WidthTheory.upgrade h.medium h.primed h.supplied

/-- Reduction to a single pairing. -/
theorem early_induction [OfferAPI] [HaveBase] (P : GField → Prop)
    (h : ∀ {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
         {B : Base} [B.Valid] {m : o.Axes} {W : o.Width},
      M.Medium → 0 < m.ρ → 0 < W.w → M.Paired B 0 m W → P (T.K 0)) :
    ∀ F, P F := by
  intro F
  obtain ⟨T,rfl⟩ := PlaceTower.exists_starting F
  obtain ⟨B,hB⟩ := HaveBase.valid
  obtain ⟨o⟩ : Nonempty OrdFrame := inferInstance
  obtain ⟨M,u⟩ := OfferAPI.plan o T B
  have hm : 0 < o.stdAxes.ρ := one_pos
  have hw : 0 < (o.width 1).w := by rw [OrdFrame.width_w zero_le_one]; exact one_pos
  exact h u.medium hm hw (u.supplied _ _ _ hm hw)

theorem early_spectrum [OfferAPI] [HaveBase] [EarlyTheory] :
    ∀ F : GField, IsSpectrum (ramPrimes F) (frobLaw F) :=
  early_induction _ fun h hm hw u => EarlyTheory.spectrum h hm hw u

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
