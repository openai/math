module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Record

/-!
Standalone bill calculations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal

variable {p : ℕ} [Fact p.Prime] {N L W : Type}
variable [Finite L] {c : LocalScene p N} {K J : Kit c.s p N L}
variable {T : Stamp c.s p N L}

lemma Bounded.receipt {b : ℝ} (h : Bounded c 1 K J b b) :
    bill c J .one = (bill c K .one).shift b := by
  have k := h.local_bounds Stamp.legal_one
  simp only [total_one_bg] at k
  exact k.2.antisymm k.1

section Slates
variable {s : Scale} {M : Type} {x : W → Book N} {f : W → L → M}

omit [Finite L] in
lemma Kit.legal_slates {K : Kit s p N L} : K.Legal (⋃ i, slate (x i) (f i)) := by
  intro _ ha
  obtain ⟨_,ha⟩ := Set.mem_iUnion.mp ha
  exact Kit.legal_slate _ ha

variable [Process] [Helpers] [Finite W] [Finite M]

/-- Factor out a family of slates. -/
lemma bill_slates (h : K.Good) (ht : T.Legal K.osc) :
    bill c (K.add (⋃ i, slate (x i) (f i))) T =
      (⨆ i, c.D.record (x i) (f i)).val * bill c K T := by
  have aux (S : Finset W) :
      bill c (K.add (⋃ i ∈ S, slate (x i) (f i))) T =
      (S.sup (fun i => c.D.record (x i) (f i))).val * bill c K T := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S _ ih =>
      have hs : K.Legal (⋃ i ∈ S, slate (x i) (f i)) := by
        intro _ ha
        obtain ⟨_,_,ha⟩ := Set.mem_iUnion₂.mp ha
        exact Kit.legal_slate _ ha
      rw [Finset.set_biUnion_insert,Set.union_comm,← Kit.add_add,
        bill_add_slate (h.add hs) ht,ih,Finset.sup_insert,State.val_sup,mul_assoc]
  let := Fintype.ofFinite W
  simpa [Finset.sup_eq_iSup] using aux Finset.univ

lemma absorb_slates (h : K.Good) (ht : T.Legal K.osc)
    (hs : (⋃ i, slate (x i) (f i)) ⊆ K.stock) :
    (⨆ i, c.D.record (x i) (f i)).val * bill c K T = bill c K T := by
  rw [← bill_slates h ht,Kit.add_eq_of_subset hs]

end Slates

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
