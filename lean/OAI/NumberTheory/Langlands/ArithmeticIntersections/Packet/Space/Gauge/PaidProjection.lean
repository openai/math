module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Cash
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutRank

/-!
# Self-financing projection with soft error
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Space.Gauge

variable {S : Space} {h : S.Gauge} {r a b : ℝ}
variable {Y F A Z V R : Cut S}

theorem Paid.soft_gap (z : h.Paid Z) (ha : 0 ≤ a) (hb : 0 ≤ b) (Y : Cut S) :
    h.soft a b Y + a * Y.rk ≤ h.cash Z + a * Z.rk + (a + b) * Y.gap Z := by
  have k := z.soft_le_add ha hb Y
  rw [drift, Cut.gap, Cut.gap, inf_comm Z] at k
  rw [Cut.gap]
  linear_combination k

theorem Paid.soft_gap_mod (z : h.Paid Z) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (yf : Y ≤ F) (f : h.Flat F) (d : Disjoint F A) :
    h.soft a b Y + a * Y.rk ≤ h.cash Z + a * Z.gap A + (a + b) * Y.gap Z := by
  refine ((z.inf (h.paid_flat f)).soft_gap ha hb Y).trans (add_le_add (add_le_add ?_
    (mul_le_mul_of_nonneg_left ?_ ha)) (mul_le_mul_of_nonneg_left ?_ (add_nonneg ha hb)))
  · have k := z.submod (h.paid_flat f)
    rw [h.cash_flat f, add_zero] at k
    exact (le_add_of_nonneg_left (h.cash_nonneg _)).trans k
  · simpa [d.symm.eq_bot] using Cut.gap_inf Z A F F
  · simpa [inf_eq_left.mpr yf] using Cut.gap_inf Y Z F F

theorem Budget.fall (k : h.Budget r (fun W => W.cut V ≤ W.cut A)) (hr : 0 ≤ r)
    (z : h.Paid Z) (t : h.Flat A) :
    h.cash (Z ⊔ A) + r * Z.gap A ≤ h.cash Z + r * Z.gap V := by
  have e := k.save_loss hr z t (fun _ w => ⟨le_rfl, w⟩)
  rw [Cut.gap, inf_comm V] at e
  rw [Cut.gap, Cut.gap]
  linear_combination e + h.cash_nonneg (Z ⊓ A)

theorem Budget.project (k : h.Budget r (fun W => W.cut V ≤ W.cut A))
    (hr : 0 ≤ r) (ha : r ≤ a) (hb : 0 ≤ b) (z : h.Paid Z) (t : h.Flat A)
    (yf : Y ≤ F) (f : h.Flat F) (d : Disjoint F A) (yr : Y ≤ R ⊔ A) :
    h.soft a b Y + a * Y.rk ≤
      h.cash Z + r * Z.gap V + (a + b) * R.gap Z + (a - r) * Z.rk := by
  have a' := hr.trans ha
  have m : Y.gap (Z ⊔ A) ≤ R.gap Z :=
    (Cut.gap_mono yr le_rfl).trans (by simpa using Cut.gap_sup R Z A A)
  have g : (Z ⊔ A).gap A = Z.gap A := by
    rw [Cut.gap, inf_eq_right.mpr le_sup_right, Cut.rk_sup_eq, add_sub_cancel_right]
  refine ((z.sup (h.paid_flat t)).soft_gap_mod a' hb yf f d).trans ?_
  rw [g]
  have e : Z.gap A ≤ Z.rk := sub_le_self _ (Cut.rk_nonneg _)
  linear_combination k.fall hr z t + (a + b) * m + (a - r) * e

end Space.Gauge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
