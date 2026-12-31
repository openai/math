module

public import OAI.NumberTheory.Langlands.ED.Diagram.Paints.Width
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Additivity of sliced degrees
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Diagram

open ArithmeticIntersections
open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {R : Arith}

open MeasureTheory Arith Filter Topology Set

variable {A : Diagram d R.B}
variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
variable {m : A.EMeter S} {E F : Set S}
variable [PencilExtension.{0}] {s : Scalar R}

namespace Paints

variable (pm : A.Paints m) (ha : s.Family univ A)
include pm ha

theorem width_projects (hE : MeasurableSet E) (W) :
    R.Projects (A W) ((pm.width ha W).cell E) ((pm.width ha W).cell Eᶜ) :=
  ⟨A.proj m E W, proj_idem m E W,
    (pm.width_cell ha W hE).symm,
    by rw [← pm.proj_width ha W hE, Meter.proj_ker _ hE]⟩

theorem degree_compl (hE : MeasurableSet E) (W) :
    bdeg (A.slice m E W) + bdeg (A.slice m Eᶜ W) = bdeg (A W) := by
  apply EReal.coe_eq_coe_iff.mp
  rw [EReal.coe_add, ← pm.d_cell ha W hE, ← pm.d_cell ha W hE.compl]
  exact (pm.width_projects ha hE W).d_add_d

theorem degree_empty (W) : bdeg (A.slice m ∅ W) = 0 := by
  apply EReal.coe_eq_coe_iff.mp
  rw [← pm.d_cell ha W .empty, Meter.cell_empty, Bundle.d_bot, EReal.coe_zero]

theorem degree_univ (W) : bdeg (A.slice m univ W) = bdeg (A W) := by
  simpa [degree_empty pm ha] using pm.degree_compl ha .empty W

theorem degree_modular (hE : MeasurableSet E) (hF : MeasurableSet F) (W) :
    bdeg (A.slice m (E ∪ F) W) + bdeg (A.slice m (E ∩ F) W) =
      bdeg (A.slice m E W) + bdeg (A.slice m F W) := by
  have k {X Y} (x : MeasurableSet X) (y : MeasurableSet Y) :
      bdeg (A.slice m X W) + bdeg (A.slice m Y W) ≤
        bdeg (A.slice m (X ∪ Y) W) + bdeg (A.slice m (X ∩ Y) W) := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add,
      ← pm.d_cell ha W x, ← pm.d_cell ha W y,
      ← pm.d_cell ha W (x.union y), ← pm.d_cell ha W (x.inter y),
      Meter.cell_union _ x y, Meter.cell_inter _ x y]
    exact Bundle.d_add_d_le ..
  have u := k hE.compl hF.compl
  rw [← compl_inter, ← compl_union] at u
  linarith [k hE hF, pm.degree_compl ha hE W, pm.degree_compl ha hF W,
    pm.degree_compl ha (hE.union hF) W, pm.degree_compl ha (hE.inter hF) W]

theorem degree_union (hE : MeasurableSet E) (hF : MeasurableSet F) (d : Disjoint E F) (W) :
    bdeg (A.slice m (E ∪ F) W) = bdeg (A.slice m E W) + bdeg (A.slice m F W) := by
  rw [← pm.degree_modular ha hE hF, disjoint_iff_inter_eq_empty.mp d, pm.degree_empty ha, add_zero]

theorem degree_null (hE : MeasurableSet E) (z : m.measure.real E = 0) (W) :
    bdeg (A.slice m E W) = 0 := by
  have r : rk ((pm.width ha W).cell E) = 0 := by
    rw [pm.width_cell ha W hE, ← slice_proj_rank, pm.slice_rank ha hE, z]
  have eq : (pm.width ha W).cell E = ⊥ :=
    (eq_of_le_of_rk_ge bot_le (by rw [r, Sb.rk_bot])).symm
  rw [← EReal.coe_eq_coe_iff, ← pm.d_cell ha W hE, eq, Bundle.d_bot, EReal.coe_zero]

theorem degree_small [Coherent R] {ι : Type*} {L : Filter ι} {E : ι → Set S} (W)
    (hE : ∀ᶠ i in L, MeasurableSet (E i))
    (small : Tendsto (fun i => m.law.real (E i)) L (𝓝 0)) :
    Tendsto (fun i => bdeg (A.slice m (E i) W)) L (𝓝 0) := by
  apply tendsto_split_degree
    (fun i => (pm.width ha W).cell (E i)) (fun i => (pm.width ha W).cell (E i)ᶜ)
  · exact hE.mono fun i e => pm.width_projects ha e W
  · exact hE.mono fun i e => pm.d_cell ha W e
  · rw [← zero_mul (brank (A 0))]
    refine (small.mul_const _).congr' ?_
    filter_upwards [hE] with i e
    simp only [Function.comp_apply, pm.width_cell ha W e, ← slice_proj_rank, pm.slice_rank ha e,
      measure_eq]

end Paints
end OAI.NumberTheory.Langlands.ED.Diagram
