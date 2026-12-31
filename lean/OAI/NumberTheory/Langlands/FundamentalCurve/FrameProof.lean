module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameAPI
public import OAI.NumberTheory.Langlands.ED.Framed.FlatProductLaw.Flat
public import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
import OAI.NumberTheory.Langlands.ED.Scalar.Valid.Calibrate
import OAI.NumberTheory.Langlands.StrictPivot
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine.Obtain
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine.CalEngine

/-!
# Frame API proofs
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections ED Shadow Forms

variable [Division] [Division.Laws] [PencilExtension.{0}]

public theorem proveHaveStrictFraming [HaveDiffuse] : HaveStrictFraming where
  arith hs _ _ _ _ he := hs.strictFraming he

public theorem proveHaveVisible [Framed.FlatProductLaw] : HaveVisible where
  engine hs := by
    intros
    apply Wires.Engine.obtain_toSt <;> assumption

variable [HaveDiffuse] [HavePricing]

lemma calibration {R : Arith} [R.Coherent] {s : Scalar R} (hs : s.Valid)
    {k : Type} [Field k] [Uncountable k] [Algebra K0 k] [Points k]
    [Points.HeightAPI k] [Points.FramesAPI k] (t : k →+* R.k) : s.Calibration t := by
  obtain ⟨_,h⟩ := HavePricing.full R
  exact hs.calibration h t

public theorem proveHaveFrameCalibration : HaveFrameCalibration where
  arith hs := by intros; exact calibration hs _
  engine hs := by
    intros
    apply Wires.Engine.calibrated_of
    · assumption
    · assumption
    · exact fun L => HavePricing.priced L _
    · exact calibration hs _

end OAI.NumberTheory.Langlands.FundamentalCurve
