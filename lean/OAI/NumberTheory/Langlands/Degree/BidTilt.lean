module

public import OAI.NumberTheory.Langlands.Degree.Bid
public import OAI.NumberTheory.Langlands.CutTilt
import OAI.NumberTheory.Langlands.Degree.DegreeProfit

/-! Conversion: a tilt optimizer gives a bid. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Degree
open Real (exp)

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (D : Degree L)

lemma bid_of_tilt (t r : ℝ) (x u : L) :
    let E := D + CutTilt.degree [(⟨exp t, Real.exp_nonneg _⟩, x)]
    E.net (r * exp t) u = ↑(E.profit (r * exp t)) →
    D.Bid t r x u ((1-r) * rk x - E.profit (r * exp t) / exp t) := by
  intro E hu
  let q := r * exp t
  let p := E.profit q
  let k := (1-r) * rk x - p / exp t
  change E.net q u = ↑p at hu
  change D.Bid t r x u k
  have id (v : L) :
      E.net q v = D v - ↑(exp t * (charge r x v - k) - p) := by
    have hr : exp t * (charge r x v - k) - p =
        q * rk v - exp t * rk (v ⊓ x) := by
      rw [charge_eq]
      unfold k q
      rw [sub_sub_eq_add_sub, mul_sub, mul_add, mul_div_cancel₀ _ (Real.exp_ne_zero t)]
      ring
    simp only [E, net, add_apply, CutTilt.degree_apply, CutTilt.bonus_cons,
      CutTilt.bonus_nil, add_zero, hr]
    rw [sub_eq_add_neg, add_assoc, sub_eq_add_neg (D v), ← EReal.coe_neg,
      ← EReal.coe_add, ← EReal.coe_neg, neg_sub, sub_eq_add_neg]; rfl

  constructor
  · have h := hu.ge
    rw [id, EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _)), ← EReal.coe_add, add_sub_cancel] at h
    exact h
  · intro v
    have h : E.net q v ≤ p := E.net_le_profit ..
    rw [id, EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _)), ← EReal.coe_add, add_sub_cancel] at h
    exact h

end OAI.NumberTheory.Langlands.Degree
