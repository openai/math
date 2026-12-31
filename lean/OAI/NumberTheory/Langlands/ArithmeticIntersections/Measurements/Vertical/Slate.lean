module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Record
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Through

/-!
# Recording a symbol in stock and as a state
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal OC Filter
open scoped NNRat ENNReal

variable {p : ℕ} [Fact p.Prime] {N L M : Type}

variable [Finite L] [Finite M]
variable {c : LocalScene p N} {K J : Kit c.s p N L}
variable {P : Probe c.D.data L} {d d' t : ℝ}
variable {x : Book N} {f : L → M} {u : Set L}

omit [Finite L] [Finite M] in
lemma Program.iUnion {ι : Type*} [Finite ι] {S : ι → Set (Offer c.s p N L)}
    (h : ∀ i, Program c K (S i)) :
    Program c K (⋃ i, S i) := by
  have aux (s : Set ι) (hs : s.Finite) : Program c K (⋃ i ∈ s, S i) := by
    induction s,hs using Set.Finite.induction_on with
    | empty => simpa using Program.nil
    | @insert i s _ _ ih =>
      rw [Set.biUnion_insert]
      exact (h i).union ih
  simpa using aux Set.univ Set.finite_univ

omit [Finite L] in
lemma program_slate : Program c K (slate x f) := by
  rw [slate, ← Set.iUnion_singleton_eq_range]
  exact .iUnion fun _ => .bit _ _

variable [Process] [Helpers]

lemma through_record (hf : K.Control x f) :
    Through c P K (c.D.record x f).val 0 := by
  intro _ _ g H hg hs T ht
  rw [← State.val_pull,Scene.pull_record,mul_comm,← Function.comp_def,
    record_mul_total hg ht ((hf.pull g).extend hs)]
  simp

lemma charge_slate (hg : K.Good) (h : Through c P K (c.D.record x f).val d) :
    Charge c P K (slate x f) d := by
  refine ⟨hg,Kit.legal_slate,?_⟩
  intro _ _ g H hh hs T ht
  have := h g hh hs ht
  rw [← State.val_pull,Scene.pull_record,mul_comm] at this
  rw [pull_slate,total_add_slate hh ht]
  exact this

lemma through_bit_iff (hg : K.Good) :
    Through c P K (c.D.record x (bitOf u)).val d ↔ Charge c P K {Offer.record x u} d := by
  constructor
  · intro h
    refine ⟨hg,Kit.legal_record,?_⟩
    intro _ _ g H hh hs T ht
    have := h g hh hs ht
    rw [← State.val_pull,Scene.pull_record,mul_comm] at this
    rw [Set.image_singleton]; rw [Offer.pull_record,total_add_record hh ht]
    simpa only [show (fun m => bitOf u (g m)) = bitOf (g ⁻¹' u) from
      funext fun _ => (bitOf_preimage ..).symm] using this
  · intro h _ _ g H hh hs T ht
    have := h.bound g hh hs ht
    rw [Set.image_singleton] at this
    rw [Offer.pull_record,total_add_record hh ht] at this
    rw [← State.val_pull,Scene.pull_record,mul_comm,
      show (fun m => bitOf u (g m)) = bitOf (g ⁻¹' u) from
        funext fun _ => (bitOf_preimage ..).symm]
    exact this

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
