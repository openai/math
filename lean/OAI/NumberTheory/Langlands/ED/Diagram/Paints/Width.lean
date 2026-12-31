module

public import OAI.NumberTheory.Langlands.ED.Diagram.Marking.Make
public import OAI.NumberTheory.Langlands.ED.Ext
public import OAI.NumberTheory.Langlands.ED.Diagram.Rank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SplitDegree

/-!
# Meter at arbitrary width and slice degree
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Diagram

open ArithmeticIntersections
open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {R : Arith}

open MeasureTheory

variable {A : Diagram d R.B}
variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
variable {m : A.EMeter S} {E F : Set S}
variable [PencilExtension.{0}] {s : Scalar R}

namespace Paints

variable (pm : A.Paints m) (ha : s.Family Set.univ A) (W : Width d)
include pm ha

theorem width_proj :
    Meter.Projections (fun E => R.gen.map (A.proj m E W)) m.measure where
  compl a := by rw [pm.proj_compl ha.determined a, AF.map_sub, AF.map_aid]
  inter a b := by rw [pm.proj_inter ha.determined a b, AF.map_seq]
  rank a := by rw [← slice_proj_rank, pm.slice_rank ha a]

/-- Meter at any width. -/
def width : Meter (Sb (R.gen (A W))) S := (pm.width_proj ha W).meter

theorem width_measure : (pm.width ha W).measure = m.measure := rfl
theorem width_law : (pm.width ha W).law = m.law := rfl

theorem proj_width (hE : MeasurableSet E) :
    (pm.width ha W).proj E = R.gen.map (A.proj m E W) :=
  (pm.width_proj ha W).proj hE

theorem width_cell (hE : MeasurableSet E) :
    (pm.width ha W).cell E = (R.gen.map (A.proj m E W)).range :=
  (pm.width_proj ha W).cell hE

theorem width_i (hE : MeasurableSet E) :
    (R.gen.map ((A.part m E).i W)).range = (pm.width ha W).cell E := by
  rw [pm.width_cell ha W hE]
  exact (Arith.gen_summand _ _ ((A.part m E).id W)).1.symm

theorem width_zero : pm.width ha 0 = m := by
  apply Meter.ext
  intro E hE
  rw [width_cell pm ha _ hE, (pm.projects hE).range]

theorem d_cell (hE : MeasurableSet E) :
    (R.asBundle (A W)).d ((pm.width ha W).cell E) = bdeg (A.slice m E W) := by
  rw [← pm.width_i ha W hE]
  exact Arith.d_summand _ _ ((A.part m E).id W)

end Paints
end OAI.NumberTheory.Langlands.ED.Diagram
