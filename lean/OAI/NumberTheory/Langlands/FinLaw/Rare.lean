module

public import OAI.NumberTheory.Langlands.FinLaw.EntropyDefs

/-!
# Entropy of an exceptional reading on a uniform sample

Rare-event estimates in Paper 4 (e.g., `rates:coarse`). The atom bound avoids
having to even compute the binary entropy of the exception by noting
nonzero atom masses are at least the original uniform atom mass.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace FinLaw

open Real

variable {α β : Type*} [Finite α] [Nonempty α]

private lemma single_atom {x : ℝ} (hx : 0 ≤ x) : x * -log x ≤ 1 - x := by
  obtain rfl|hx := hx.eq_or_lt
  · norm_num
  rw [← log_inv]
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hx)) hx.le).trans ?_
  rw [mul_sub, mul_inv_cancel₀ hx.ne', mul_one]

lemma unif_entropy_of_atom (X : α → β) (b : β) :
    (unif α).entropy X ≤ (unif α).prob {x | X x ≠ b} * (1 + log (Nat.card α)) := by
  let q := unif α
  let p := q.map X
  let A := {x | X x = b}
  let B := {x | X x ≠ b}
  let i := A.indicator fun _ => (1:ℝ)
  let j := B.indicator fun _ => (1:ℝ)
  have ha : q.expect i = p b := (q.map_apply X b).symm
  have hb : q.expect j = 1 - p b := by
    rw [eq_sub_iff_add_eq, ← ha, ← q.expect_add]
    convert q.expect_const 1 using 2
    ext x; by_cases h : X x = b <;> simp [i, j, A, B, h]
  change p.expect p.info ≤ q.expect j * _
  calc
    _ = q.expect (p.info ∘ X) := q.expect_map X _
    _ ≤ q.expect (fun x => i x * p.info b + j x * log (Nat.card α)) := by
      refine q.expect_mono fun x _ => ?_
      by_cases h : X x = b
      · simp [i, j, A, B, h]
      · have hn : (0 : ℝ) < Nat.card α := by exact_mod_cast Nat.card_pos
        have hm : (Nat.card α : ℝ)⁻¹ ≤ p (X x) := by
          rw [show p (X x) = (unif α).prob {z | X z = X x} from q.map_apply X _, prob_unif,
            ← one_div, div_le_div_iff_of_pos_right hn]
          let : Nonempty {z | X z = X x} := ⟨⟨x,rfl⟩⟩
          exact_mod_cast Nat.card_pos
        simpa [i, j, A, B, h, info] using neg_le_neg (log_le_log (inv_pos.mpr hn) hm)
    _ ≤ _ := by
      rw [expect_add, expect_mul_const, expect_mul_const, ha, hb, mul_add, mul_one]
      exact add_le_add_left (single_atom (p.nonneg b)) _

end FinLaw
end OAI.NumberTheory.Langlands
