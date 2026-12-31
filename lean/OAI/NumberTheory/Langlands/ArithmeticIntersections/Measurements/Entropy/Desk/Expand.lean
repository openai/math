module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Invoice

/-!
Deliver on invoices of n lanes by treating n as a vector width.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Desk

variable {lens : Unit} [Observer lens]

open Thin Filter _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal NumberField Multiset
open Real (log)
open scoped Topology

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {T : Teller V} {m : ℕ} {L M : Type}
  [Finite L] [Nonempty L] [Finite M] [Nonempty M]
variable {t : Ticket} {n : ℕ}

/-- Packaging n lanes for delivery. -/
abbrev Ticket.vector (t : Ticket) (n : ℕ) : Ticket where
  o := t.o
  energy := n*t.energy
  C := t.C
  X := Fin n → t.X
  allowed := {s | ∀ i, (fun f => f i) '' s ∈ t.allowed}
  P := t.P
  Test := Fin n × t.Test
  code j x := t.code j.2 (x j.1)
  a j := t.a j.2
  b j := t.b j.2
  m j := t.m j.2

lemma Ticket.vector_marks {s : Raster V L} (y : Fin n → L → t.X) :
    (t.vector n).Marks s (fun l i => y i l) ↔ ∀ i, t.Marks s (y i) := by
  constructor
  · intro h i
    have b := h.valid i
    rw [← Set.range_comp] at b
    refine ⟨b,fun w => (h.typed w).mono ?_,fun w j => h.tag w (i,j)⟩
    rw [info_pi y]
    exact le_iSup (fun i => info (y i)) i
  · intro h
    refine ⟨fun i => ?_,fun w => ?_,fun w i => (h _).tag w i.2⟩
    · rw [← Set.range_comp]
      exact (h i).valid
    · rw [info_pi y]
      exact .iSup fun i => (h i).typed w

lemma Ticket.On.vector {A : Stack V L} {a} (h : t.On A n a) :
    ∃ d y, (t.vector n).Marks (focus A d) y ∧ a = (t.vector n).actor d y := by
  obtain ⟨_,d,y,h,rfl⟩ := h
  exact ⟨d,_,(Ticket.vector_marks y).mpr h, by rw [Lot.actor,info_pi y]⟩

lemma unwrap (hn : 0 < n) (a : Fill T.P T.rigid (t.vector n)) :
    ∃ b : Basket T t, n * (T.h b.u / b.n) = T.h a.u / a.n := by
  let y (i) (j) (l) := a.lane i l j
  let f : Fin (a.n*n) ≃ Fin a.n × Fin n := finProdFinEquiv.symm
  refine ⟨⟨_,a.u,fun k => y (f k).1 (f k).2,Nat.mul_pos a.pos hn,a.legal,?_,?_,?_⟩,?_⟩
  · rw [Nat.cast_mul,mul_assoc]
    exact a.ready
  · rw [f.iSup_comp (g := fun ij => info (y ij.1 ij.2)),iSup_prod,a.joint]
    exact iSup_congr fun i => info_pi (y i)
  · exact fun ρ h k => (Ticket.vector_marks _).mp (a.marks ρ h _) (f k).2
  · change ↑n * (T.h a.u / ↑(a.n*n)) = _
    rw [Nat.cast_mul]
    have := a.pos
    field_simp

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
