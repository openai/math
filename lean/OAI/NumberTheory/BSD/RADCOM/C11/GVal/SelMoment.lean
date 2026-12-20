module

public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Coupled
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Selector
public import OAI.NumberTheory.BSD.RADCOM.Selector.SheetDefs
import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Law
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Sheet

/-!
# Letter grade selector moment
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open MeasureTheory Sheet OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Length] [C.Ranked] {W : C.Ob}

theorem Label.selOf_sum {α Λ : Type*} [MeasurableSpace α]
    [Fintype Λ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ]
    (L : Label W.End α) {f : α → Λ} (hf : Measurable f) (u : Λ → ℝ) :
    ∑ t, len ((L.selOf f hf).cut {t}) * u t = ∫ x, u (f x) ∂L.law := by
  rw [← integral_map hf.aemeasurable (measurable_of_finite u).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun i _ => ?_
  change len (L.proj (f ⁻¹' {i})).im * u i = _
  rw [Arr.len_im, L.len_proj (hf (measurableSet_singleton i))]
  rw [smul_eq_mul, Measure.real, Measure.real, Measure.map_apply hf (measurableSet_singleton i)]

namespace C11.CoupledPlane

variable [C.Tensor] [C.Reg]
variable {S : Finset TBin} {L : Label W.End GVal}
variable {β : Beta} {cen unc : Plane β W} (h : CoupledPlane S cen unc L)
include h
variable [Nonempty S]

theorem gradeSel_sum (u : TBin → ℝ) :
    ∑ t : S, len ((L.gradeSel S).cut {t}) * u t.val = ∫ x, u x.t ∂L.law := by
  refine (L.selOf_sum (GVal.bin_measurable S) (fun t => u t.val)).trans (integral_congr_ae ?_)
  exact h.grade.t_mem.mono fun _ hx => congrArg u (GVal.bin_val S hx)

theorem sel_det :
    ∑ t : S, len ((L.gradeSel S).cut {t}) * (t.val.det : ℝ) = 0 := by
  rw [h.gradeSel_sum (fun T => (T.det : ℝ))]
  simpa only [realM_det] using h.grade.det

theorem sel_entry (i j) :
    ∑ t : S, len ((L.gradeSel S).cut {t}) * (t.val i j : ℝ) = 0 :=
  (h.gradeSel_sum (fun T => (T i j : ℝ))).trans (h.grade.gradeLaw.entry_mean_r i j)

end C11.CoupledPlane
end OAI.NumberTheory.BSD.RADCOM
