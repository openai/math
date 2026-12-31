module

public import OAI.NumberTheory.Langlands.Bose.Measure

public section

open MeasureTheory
namespace OAI.NumberTheory.Langlands.Bose

instance : SigmaFinite slice := by unfold slice; infer_instance
instance : SigmaFinite liquid3 := by unfold liquid3; infer_instance

end OAI.NumberTheory.Langlands.Bose
