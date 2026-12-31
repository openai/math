module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.BlendBasic

/-!
# Records and geometry

Translation of records. Records imply simple width bounds
even before the book-specific geometry.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C] {good : C → Prop} {N : Type}
variable {L I : Type} [Finite L] [Finite I]
variable (p : Scene C (RayStar N) good)

theorem vert_record_val (t : ℝ) (x) (a : L → I) :
    p.vert t (p.record x a).val = (p.record (higher t x) a).val :=
  p.vert_score _ _ _ _

theorem vertState_records [DecidableEq (Book N)] (t : ℝ) (w) (a : L → I) :
    p.vertState t (p.records w a) = p.records (w.image (higher t)) a := by
  induction w using Finset.induction_on with
  | empty => simp
  | insert x w _ ih => simp [ih, vert_record]

theorem vert_records [DecidableEq (Book N)] (t : ℝ) (w) (a : L → I) :
    p.vert t (p.records w a).val = (p.records (w.image (higher t)) a).val :=
  congrArg State.val (p.vertState_records t w a)

theorem records_union [DecidableEq (Book N)] (w u : Finset (Book N)) (a : L → I) :
    p.records (w ∪ u) a = p.records w a ⊔ p.records u a :=
  Finset.sup_union

theorem records_mono {w u : Finset (Book N)} (h : w ⊆ u) (a : L → I) :
    p.records w a ≤ p.records u a := Finset.sup_mono h

private lemma log_pos : 0 < Real.log (Nat.card Bool) := by
  apply Real.log_pos
  simp

theorem width_higher [DecidableEq (Book N)] (t : ℝ) (w) :
    p.width (w.image (higher t)) = p.width w := by
  rcases Finset.eq_empty_or_nonempty w with rfl | hw
  · simp
  have h := p.price_vert t (p.records (L := Bool) w id).val
  rw [vert_records, price_records_id _ _ (hw.image _), price_records_id _ _ hw,
    EReal.coe_eq_coe_iff] at h
  exact mul_right_cancel₀ log_pos.ne' h

theorem width_mono : Monotone p.width := by
  intro w u h
  rcases Finset.eq_empty_or_nonempty w with rfl | hw
  · rw [p.law.width_empty]
    exact p.law.width_nonneg u
  have h' := Probe.price_mono (State.val_mono (p.records_mono (L := Bool) h id))
  rw [price_records_id _ _ hw, price_records_id _ _ (hw.mono h), EReal.coe_le_coe_iff] at h'
  exact le_of_mul_le_mul_right h' log_pos

theorem records_union_cost [DecidableEq (Book N)] [Nonempty I] {x} {w u : Finset (Book N)}
    (hw : x ∈ w) (hu : x ∈ u) (a : L → I) :
    (p.records (w ∪ u) a).val ≤
      (p.records w a).val.shift (p.width u * Real.log (Nat.card I) : ℝ) := by
  have h := mul_le_mul_right (p.records_cost hu a) (p.records w a).val
  rw [Probe.mul_shift, ← State.val_sup, ← State.val_sup, sup_eq_left.mpr (p.record_mem hw a),
    ← p.records_union] at h
  exact h

theorem width_union_le [DecidableEq (Book N)] {x} {w u : Finset (Book N)}
    (hw : x ∈ w) (hu : x ∈ u) :
    p.width (w ∪ u) ≤ p.width w + p.width u := by
  have h := Probe.price_mono (p.records_union_cost (L := Bool) hw hu id)
  rw [Probe.price_shift, price_records_id _ _ ⟨_,Finset.mem_union_left _ hw⟩,
    price_records_id _ _ ⟨_,hw⟩, ← EReal.coe_add, ← add_mul, EReal.coe_le_coe_iff] at h
  exact le_of_mul_le_mul_right h log_pos

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene
