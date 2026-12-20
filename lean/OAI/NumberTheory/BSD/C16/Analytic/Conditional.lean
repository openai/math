module

public import OAI.NumberTheory.BSD.C16.AnalyticDef
public import OAI.NumberTheory.RankCircuits.XL.Modularity
import OAI.NumberTheory.BSD.C16.Analytic.Scalar
import OAI.NumberTheory.BSD.C16.Analytic.Second

namespace OAI.NumberTheory.BSD.C16.Analytic
open RankCircuits

public theorem conditional
    (har : Arithmetic) (hp : PNT.Effective) (hm : XL.Modularity) :
    BSD.EstablishAnalyticInput where
  step E a L hL ha := by
    obtain ⟨N,hN,⟨F⟩⟩ := CurveForm.obtain_form hm E
    rw [F.unique hL] at ha
    exact ⟨F.second,F.estimate har ha,ScalarRamp.estimate hp⟩

end OAI.NumberTheory.BSD.C16.Analytic
