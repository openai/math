module

public import OAI.NumberTheory.Langlands.ED.Model.Group
public import OAI.NumberTheory.Langlands.ED.CurveLaw
public import OAI.NumberTheory.Langlands.ED.FramedLaw
public import OAI.NumberTheory.Langlands.ED.GeometryAPI
public import OAI.NumberTheory.Langlands.ED.Rigid
public import OAI.NumberTheory.Langlands.ED.Diagonal

/-! # Data to instantiate the division geometry -/

public section

namespace OAI.NumberTheory.Langlands.ED

/-- Ensemble including a torsion existence assertion (leaving room to choose
a gauge). -/
structure Ensemble [Curve] where
  [orig : OriginData]
  [curveLaw : CurveLaw]
  [lines : LineData]
  [rigid : Rigid]
  [fiberLaw : FiberLaw]
  [division : Division]
  [realize : Realize]
  [laws : Division.Laws]
  [geometryLaw : GeometryLaw]
  [framedLaw : FramedLaw]
  [maskLaw : MaskLaw]
  torsion : ∃ _ : TorsionData, TorsionLaws

@[expose] def OnModel : Prop :=
  ∃ _ : Model.GroupReady, Nonempty (@Ensemble Model.curve)

end OAI.NumberTheory.Langlands.ED
