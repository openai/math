module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Pool.Smooth.PoolFiber
public import OAI.NumberTheory.Langlands.GridPrint

/-! # Prints for selected geometries -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Pool

open EN MeasureTheory

variable {K L : LabelKit} {R : Grid K L}
    {C : Ac} [Tensor C] [Rows C] {S : LMS C} {F : SGFun L.groupoid (Row.core C)}
    {G : Geo L}

section

variable (P : Pool R G) (p : Print G S F 1)

def stamp (t) : Print P.geo S ((R.part t).sg.seq F) t where
  app x := p (P.selector.rep t x)
  dist_sq x y := by rw [p.dist_sq,P.selector.dist_sq]; exact one_mul _
  map_zero A := by rw [P.selector.rep_zero,p.map_zero]
  centered _ := p.centered _
  map_push e x := by rw [P.selector.rep_push,p.map_push]; rfl
  map_tens x y := by rw [P.selector.rep_tens,p.map_push,p.map_tens,← S.act_trans]; rfl

theorem coherent_stamp {A} (x : State P.geo A) :
    R.Coherent F (A := A) (fun t => P.stamp p t x) :=
  (R.coherent_print p (P.rep x)).mpr (P.consistent (P.mem_rep x))

end

namespace Smooth

variable {P : Pool R G} {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    {μ : Measure Ω} {H : Ω → Geo L} {E : PixelAmbient G μ H}
    (h : P.Smooth E) (ω) (p : Print (H ω) S F 1)

def stamp (t) : Print (h.pixels.fiber ω) S ((R.part t).sg.seq F) t where
  app x := p (h.report ω x t)
  dist_sq x y := by rw [p.dist_sq,h.dist_report_sq]; exact one_mul _
  map_zero A := by rw [h.report_zero,p.map_zero]
  centered _ := p.centered _
  map_push e x := by rw [h.report_push,p.map_push]; rfl
  map_tens x y := by rw [h.report_tens,p.map_push,p.map_tens,← S.act_trans]; rfl

theorem coherent_stamp {A} (x : State (h.pixels.fiber ω) A) :
    R.Coherent F (A := A) (fun t => h.stamp ω p t x) :=
  (R.coherent_print p (h.report ω x)).mpr (h.report_consistent ω x)

end Smooth
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Pool
