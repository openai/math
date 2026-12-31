module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import OAI.NumberTheory.Langlands.LFieldCountable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.Separation.Meso
public import OAI.NumberTheory.Langlands.OCRealization

/-!
# The single-field existence theorem: interface

For Paper 1 Theorem `exist:prescribed`, before tuning, ultralimit over
fields (and scales) and existential closure.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open OC Separation

/-- With uniform thresholds for mesoscopic seed existence over **all totally complex**
fields and (injective-size) scales, a single-field realization. -/
class FieldMeso : Prop where
  exists_pred : ∃ P : ClassPred, UniformMeso P ∧
    ∀ (F : LField) [NumberField.IsTotallyComplex F] (s : Scale), Function.Injective s.K →
      ∃ (R : Arith) (_ : LengthComplete R.N), R.Full ∧ R.Trimmed ∧
        P R.N ∧ ∃ d : Data s R, d.Good F

open _root_.NumberField in
theorem cofinal_complex (F : LField) : ∃ E ≥ F, IsTotallyComplex E := by
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgClosure ℚ) zero_lt_two
  let E := F ⊔ LField.gen i
  obtain ⟨x,hx⟩ := LField.gen_le.mp (show LField.gen i ≤ E from le_sup_right)
  refine ⟨E, le_sup_left, ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.mp fun hw => ?_⟩⟩
  let f := InfinitePlace.embedding_of_isReal hw
  have h : x ^ 2 = -1 :=
    E.emb.injective (by rw [map_pow,hx,map_neg,map_one,hi])
  apply not_le_of_gt (neg_lt_zero.mpr zero_lt_one : (-1 : ℝ) < 0)
  rw [← map_one f, ← map_neg, ← h, map_pow]
  exact sq_nonneg _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
