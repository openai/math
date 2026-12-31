module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Cash
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutRank
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight

/-!
# Finite column charge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Space.Gauge

variable {S : Space} {h : S.Gauge} {Y X Z : Cut S} {t : ℝ} {ι : Type*}

/-- A finite-budget column inequality.

We adjoin each `F i`, charging t times the rank increment. This works if
`F i` specializes into Y through some budget t; then its specialization
also lies in Z's up to a loss due to Z missing part of Y.
-/
theorem column_loss (ht : 0 ≤ t) (F : ι → Cut S) (a : Finset ι)
    (flat : ∀ i ∈ a, h.Flat (F i))
    (b : ∀ i ∈ a, h.Budget t (fun W => W.cut (F i) ≤ W.cut Y)) (z : h.Paid Z) :
    t * (a.sup F).gap Z ≤ h.cash Z + (a.card * t) * Y.gap Z := by
  classical
  induction a using Finset.induction_on generalizing Z with
  | empty =>
    simp [Cut.bot_gap, h.cash_nonneg]
  | @insert i a hi ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    have f := flat i (Finset.mem_insert_self ..)
    have k := ih (fun j hj => flat j (Finset.mem_insert_of_mem hj))
      (fun j hj => b j (Finset.mem_insert_of_mem hj))
      (z.sup (h.paid_flat f))
    have w := (b i (Finset.mem_insert_self ..)).save_loss ht z f
      (fun W k => ⟨k, le_rfl⟩)
    have l := mul_le_mul_of_nonneg_left
      (Cut.gap_anti_right (le_sup_left (a := Z) (b := F i)) Y)
      (mul_nonneg (Nat.cast_nonneg a.card) ht)
    have r : (F i ⊔ a.sup F).gap Z =
        (F i).rk - (Z ⊓ F i).rk + (a.sup F).gap (Z ⊔ F i) := by
      rw [Cut.gap_eq, Cut.gap_eq, Cut.rk_sup Z, sup_comm (F i ⊔ _), ← sup_assoc, sup_comm (a.sup F)]
      ring
    rw [r]
    linarith only [w, k, l, h.cash_nonneg (Z ⊓ F i)]

theorem column_bound (ht : 0 ≤ t) (F : ι → Cut S) (a : Finset ι)
    (flat : ∀ i ∈ a, h.Flat (F i))
    (b : ∀ i ∈ a, h.Budget t (fun W => W.cut (F i) ≤ W.cut Y))
    (x : X ≤ a.sup F) (z : h.Paid Z) :
    t * (X.rk - Z.rk) ≤ h.cash Z + (a.card * t) * Y.gap Z :=
  (mul_le_mul_of_nonneg_left ((Cut.sub_le_gap X Z).trans (Cut.gap_mono_left x Z)) ht).trans
    (column_loss ht F a flat b z)

end Space.Gauge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
