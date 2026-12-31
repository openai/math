module

public import OAI.NumberTheory.Langlands.ED.Diagram.Proj
public import OAI.NumberTheory.Langlands.ED.Diagram.Summand.Pencil
public import OAI.NumberTheory.Langlands.ED.Horizontal
public import OAI.NumberTheory.Langlands.Meter.Law
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SplitDegree

/-!
# Rank and measure of slices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Diagram

open ArithmeticIntersections
open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {R : Arith}


open MeasureTheory Arith

variable {A : Diagram d R.B}
variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
variable {m : A.EMeter S} {E F : Set S}
variable {s : Scalar R}

theorem slice_family (ha : s.Family Set.univ A) (m : A.EMeter S) (E : Set S) :
    s.Family Set.univ (A.slice m E) :=
  ⟨ha.valid, ha.upper, (A.part m E).pencil ha.pencil ha.effective⟩

theorem slice_proj_rank (m : A.EMeter S) (E : Set S) (W) :
    brank (A.slice m E W) = rk (R.gen.map (A.proj m E W)).range := by
  let b := A.part m E
  change _ = rk (R.gen.map (b.p W ≫ₐ b.i W)).range
  have h := gen_summand _ _ (b.id W)
  rw [h.1, h.2]; rfl

theorem measure_eq (m : A.EMeter S) (E : Set S) :
    m.measure.real E = m.law.real E * brank (A 0) := by
  rw [m.measureReal_eq_mul_law, Sb.rk_top, Sb.rk_bot, sub_zero, mul_comm]
  rfl

namespace Paints

variable (pm : A.Paints m)
include pm

theorem slice_base (hE : MeasurableSet E) :
    brank (A.slice m E 0) = m.measure.real E := by
  rw [slice_proj_rank, (pm.projects hE).range, m.measureReal_apply hE, Sb.rk_bot, sub_zero]

theorem slice_horizontal (ha : s.Horizontal A) (hs : s.Valid)
    (hE : MeasurableSet E) (hp : 0 < m.law.real E) :
    s.Horizontal (A.slice m E) :=
  ⟨(slice_family (ha.family hs) m E).pencil,
    by rw [pm.slice_base hE, measure_eq]; exact mul_pos hp ha.pos⟩

theorem slice_rank [PencilExtension.{0}] (ha : s.Family Set.univ A)
    (hE : MeasurableSet E) (W) :
    brank (A.slice m E W) = m.measure.real E := by
  rw [(slice_family ha m E).brank_apply W, pm.slice_base hE]

end Paints
end OAI.NumberTheory.Langlands.ED.Diagram
