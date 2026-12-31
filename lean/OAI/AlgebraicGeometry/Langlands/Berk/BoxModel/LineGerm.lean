module

public import OAI.AlgebraicGeometry.Langlands.RatStudy
public import OAI.AlgebraicGeometry.Langlands.Berk.BoxModel
public import OAI.NumberTheory.Langlands.Study.StudyLine

/-! # Study germs in a line box -/

@[expose] public section

noncomputable section
open Topology Filter Set Polynomial

namespace OAI.AlgebraicGeometry.Langlands.Berk.BoxModel

open NumberTheory.Langlands

open Study

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid K A]
  {t : A} {b : BLine.Box K}
  (h : BoxModel K t b)

private theorem poly_eval (p : K[X]) {z : K} (hz : BLine.pt z ∈ b.set) :
    p.eval z = h.point z (aeval t p) := by
  rw [← aeval_algHom_apply, h.point_apply hz]
  rfl

/-- Completed-perfection germs in the box give germs in the line study. -/
theorem mem_line {x} (hx : x ∈ interior b.set)
    {f : (A →ₐ[K] K) → K} (hf : RegAt (h.chart.e x) f) :
    f ∘ h.point ∈ (Study.line K).germ x :=
  mem_line_germ.mpr (h.dense.approxAt (h.chart.tendsto_point hx)
    (h.chart.source_cn hx)
    (fun p => ⟨_, mem_poly.mpr ⟨p,rfl⟩, fun _ hz => h.poly_eval p (interior_subset hz)⟩) hf)

theorem study_le_line {x} (hx : x ∈ interior b.set) :
    h.chart.study.germ x ≤ (Study.line K).germ x := by
  intro f hf
  have e : f =ᶠ[x.cn] (f ∘ h.chart.coord) ∘ h.point := by
    filter_upwards [h.chart.source_cn hx] with z hz
    exact congrArg f (h.chart.coord_point hz).symm
  have hh := (h.chart.reg_iff hx).mpr (h.chart.study.germ_congr hx hf e)
  exact (Study.line K).germ_congr trivial (h.mem_line hx hh) e.symm

theorem admissible_chart (hL : LineFacts K) : h.chart.study.Admissible := by
  intro x hx
  refine hL.spot_of_le _ _ hx ?_ (h.study_le_line hx)
  refine h.chart.study.germ_congr hx (h.chart.regOn_eval t x hx) ?_
  filter_upwards [h.chart.source_cn hx] with z hz
  exact h.point_apply (interior_subset hz)

end OAI.AlgebraicGeometry.Langlands.Berk.BoxModel
