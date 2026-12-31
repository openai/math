module

public import OAI.NumberTheory.Langlands.LocalSample
public import OAI.NumberTheory.Langlands.UFrame.RepeatExact

@[expose] public section

namespace OAI.Logic.Langlands

open NumberTheory.Langlands

open MeasureTheory
open scoped Ac

universe u

/-- Repeat on a nonprincipal ultrafilter at the chosen evaluation. -/
theorem evalSampleKit [Serre.Available.{u}] [LocalLimitsKit.{0,u}] : EvalSampleKit.{u} where
  exists_sample e :=
    ⟨{ D := UFrame.omega.evalLimit e
       scalar := UFrame.omega.evalLimit_subsingleton e
       F := UFrame.omega.repeatST (Measure.dirac e)
       good := UFrame.omega.localTensor_repeatST _
       len_eq := UFrame.omega.len_specialize e }⟩

end OAI.Logic.Langlands
