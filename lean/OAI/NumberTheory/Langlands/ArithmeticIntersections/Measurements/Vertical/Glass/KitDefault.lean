module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Maximum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Bill
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Record

/-!
At default grades, kit format. The finite record memory is absorbed into the bill.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}
variable [Finite L] {c : LocalScene p N} {K : Kit c.s p N L}
  {T : Stamp c.s p N L}

variable [Process] [Helpers]

theorem exists_memory (h : K.Good) (ht : T.Legal K.osc) (s : Finset ℝ) :
    ∃ A, Realized A ∧ (∀ x ∈ s, Keeps c A x (K.RelV x)) ∧
      A.val * bill c K T = bill c K T := by
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥,.bot,by simp,one_mul _⟩
  | @insert t s _ ih =>
    obtain ⟨A,ha,m,a⟩ := ih
    obtain ⟨k,hk,r⟩ := K.exists_rep (0,t)
    refine ⟨_,ha.sup (.memo c t k),?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact ⟨k,r,le_sup_right⟩
      · exact (m _ hx).mono le_sup_left
    · rw [State.val_sup,mul_assoc,bill_record_mul h ht hk,a]

variable [Nontrivial N]

/-- Vertical gate estimate at default grades. -/
theorem kit_default (h : K.Good) (ht : T.Legal K.osc)
    {G : Gate c.s p L} {cost : ℝ}
    (hg : Fit K.osc G c.frame (K.RelV G.time) cost) :
    c.frame.quoteGate c.reader K.osc T G ≤ (bill c K T).shift cost := by
  obtain ⟨A,ha,m,a⟩ := exists_memory h ht (insert G.time (cuts K.osc))
  calc
    _ ≤ A.val * c.frame.quoteGate c.reader K.osc T G := by
      simpa only [one_mul] using mul_le_mul_left A.one_le (c.frame.quoteGate c.reader K.osc T G)
    _ ≤ (A.val * c.frame.quote c.reader K.osc T).shift cost :=
      at_default h.toGood ht _ hg ha (m _ (Finset.mem_insert_self ..))
        (fun x hx ↦ m x (Finset.mem_insert_of_mem hx))
    _ ≤ _ := Probe.shift_mono ((mul_le_mul_right quote_le_bill _).trans a.le) le_rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
