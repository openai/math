module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Sheet
public import Mathlib.RingTheory.Idempotents

/-! # Labels at finite sets -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Label

variable {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I]

theorem event_finset {R : Type*} [Ring R] [MetricSpace R]
    (L : Label R I) (s : Finset I) :
    L.event s = ∑ i ∈ s, L.event {i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.coe_insert, ← Set.singleton_union, event_union_disjoint _
      (measurableSet_singleton _) s.measurableSet (by simpa), Finset.sum_insert hi, ih]

theorem completeOrthogonal [Fintype I] {R : Type*} [Ring R] [MetricSpace R]
    (L : Label R I) : CompleteOrthogonalIdempotents (fun i => L.event {i}) where
  idem i := L.event_idem _
  ortho i j h := L.event_ortho (by simpa)
  complete := by rw [← event_finset, Finset.coe_univ, event_univ]

theorem cut_finset {C : Sheet} [C.Length] [C.Ranked] {X : C.Ob}
    (L : Label X.End I) (s : Finset I) :
    L.cut s = s.sup (fun i => L.cut {i}) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.coe_insert, ← Set.singleton_union, cut_union _ (measurableSet_singleton _)
      s.measurableSet, Finset.sup_insert, ih]

end OAI.NumberTheory.BSD.RADCOM.Label
