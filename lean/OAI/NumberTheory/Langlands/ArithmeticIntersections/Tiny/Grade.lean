module

public import OAI.NumberTheory.Langlands.LMS.Disintegration.AggregateDefs
public import OAI.NumberTheory.Langlands.LMS.Grading

/-! # Grading in disintegrations -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
open MeasureTheory Filter LMS
open scoped Topology
variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {L : Ω → LMS C} {S : LMS C} (d : Disintegration S μ L)


theorem rel_grading {A B : Row C} (h : A.Same B)
    {z : S h.sum} {f} (hz : d.Rel z f) :
    d.Rel (S.proj h z) (fun i => (L i).proj h (f i)) ∧
    d.Rel (S.rest h z) (fun i => (L i).rest h (f i)) := by
  obtain ⟨a, y, hy⟩ := S.exists_sum_le h z
  obtain ⟨x, b, hx⟩ := S.exists_sum_ge h z
  have h1 := (((d.rel_rep a).sum (d.rel_rep y) h).le_iff hz).mp hy
  have h2 := (hz.le_iff ((d.rel_rep x).sum (d.rel_rep b) h)).mp hx
  have cut := (d.rel_rep a).sum (d.rel_rep b) h
  constructor
  · have e := (((d.rel_rep (S.proj h z)).sum (d.rel_rep b) h).eq_iff (hz.sup cut)).mp
      (S.sup_sum_cut h hy hx).symm
    filter_upwards [e, h1, h2] with i hi hy hx
    rw [(L i).sup_sum_cut h hy hx, sum_inj] at hi
    exact hi.1
  · have e := (((d.rel_rep a).sum (d.rel_rep (S.rest h z)) h).eq_iff (hz.inf cut)).mp
      (S.inf_sum_cut h hy hx).symm
    filter_upwards [e, h1, h2] with i hi hy hx
    rw [(L i).inf_sum_cut h hy hx, sum_inj] at hi
    exact hi.2

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
