module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Model.Bill

/-!
# Vertical heads: one sign suffices
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Model

variable {I J W : Type} [Fintype J] [Nonempty J] [Finite W] [Nonempty W]
variable {m : Model I J W} (h : m.Valid) (hx : m.point.re = 0)
include h hx

omit [Nonempty J] [Fintype J] [Nonempty W] in
lemma contact_sign {i : I} {q} (hq : m.g q ≤ m.head i q) :
    sign q = sign m.point := by
  have pos : 0 < q.im * m.point.im := by
    simp [head, hx] at hq
    linarith [h.h_neg i, h.g_nonneg q]
  rcases mul_pos_iff.mp pos with ⟨a, b⟩|⟨a, b⟩
  · simp [sign, a.not_gt, b.not_gt]
  · simp [sign, a, b]

variable {active} (ha : m.Live active) (i : I)
include ha

theorem permits_axis {t : Bool → J → ℝ} (ht : ∀ x j, 0 ≤ t x j) :
    m.Permits i (max 1 (∑ j ∈ active i, Real.exp (-t (sign m.point) j)))
      (m.billFee i (active i) t) := by
  have hs q (_ : m.g q ≤ m.head i q) j (hj : m.clause i j q ≤ m.head i q) :
      j ∈ active i := by
    by_contra hn; exact hj.not_gt (ha i j hn q)
  refine m.permits_bill_signed i _ _ ht (h.h_neg i) hs
    (fun sg => if sg = sign m.point then active i else ∅) ?_ (le_max_left ..) ?_
  · intro q hq j hj
    simpa [contact_sign h hx hq] using hs q hq j hj
  · rw [Finset.sum_eq_single (sign m.point)]
    · rw [ite_eq_left rfl]; exact le_max_right ..
    · intro b _ hn; rw [ite_eq_right hn, Finset.sum_empty]
    · simp

theorem permits_axis_zero :
    m.Permits i (max (1 : ℝ) (active i).card) 0 := by
  have high (sg) : high (active i) 0 sg = 0 := by
    unfold high
    split
    · simp
    · rfl
  have bill (q) : m.bill i (active i) 0 q = 0 := by
    simp [Model.bill, rates, high]
  simpa [billFee, bill] using permits_axis h hx ha i (t := 0) (fun _ _ => le_rfl)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Model
