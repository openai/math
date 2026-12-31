module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Debit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain

/-! Total + transverse cost of an isogeny -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

variable {R : Arith} {A B : R.Bundle} {e : IsoA A.gen B.gen}

theorem Integral.invBill (h : A.Integral B e.hom) :
    R.deg (B.domain A e.inv).quot = B.deg - A.deg := by
  rw [← h.rat.im_eq_domain]
  obtain ⟨i,hi⟩ := h
  rw [← hi, im_map]
  have hm := (A.monic_map_iff B i).mp (by rw [hi]; exact e.hom_monic)
  have d := R.deg_exact (show ShortExactA i i.range.proj from
    ⟨hm,i.exact_range,i.range.proj_epic⟩)
  unfold deg
  rw [d, add_sub_cancel_left]

theorem Integral.debits_le (h : A.Integral B e.hom) (ℓ : R.TorsionLength)
    (le : ∀ X [IsTorsion X], ℓ X ≤ R.deg X) :
    ℓ.debit A B e.hom + ℓ.debit B A e.inv ≤ B.deg - A.deg := by
  have := h.rat.inv.torsion_fee
  rw [ℓ.debit_zero h, zero_add, ← h.invBill]
  exact le _

