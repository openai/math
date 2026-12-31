module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameAPI
public import OAI.NumberTheory.Langlands.ED.Framed.FlatProductLaw.Flat
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
import OAI.CategoryTheory.Langlands.DiffuseClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing.MeterClosureBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.FrameProof

/-!
# Closure for frame pricing and visibility

Relative to ED Division spine (+ FlatProductLaw for visibility).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ED

variable [Division] [Division.Laws] [PencilExtension.{0}]

public theorem HaveStrictFraming.proved : HaveStrictFraming := by
  exact proveHaveStrictFraming

public theorem HaveFrameCalibration.proved : HaveFrameCalibration := by
  let := HavePricing.proved
  exact proveHaveFrameCalibration

public theorem HaveVisible.proved [Framed.FlatProductLaw] : HaveVisible := by
  exact proveHaveVisible

end OAI.NumberTheory.Langlands.FundamentalCurve
