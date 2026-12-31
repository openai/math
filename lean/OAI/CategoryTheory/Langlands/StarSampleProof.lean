module

public import OAI.NumberTheory.Langlands.StarSample
public import OAI.NumberTheory.Langlands.LocalRealizationProof
public import OAI.NumberTheory.Langlands.LocalWindow

public section
namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

universe u

open MeasureTheory

instance [Serre.Available.{u}] [LocalLimitsKit.{0,u}] [WindowLimitsKit.{0,u}] :
    StarSampleKit.{u} where
  sample e := by
    let s : e.Sample :=
      { D := UFrame.omega.evalLimit e
        scalar := UFrame.omega.evalLimit_subsingleton e
        F := UFrame.omega.repeatST (Measure.dirac e)
        good := UFrame.omega.localTensor_repeatST _
        len_eq := UFrame.omega.len_specialize e }
    let r := Realization.repeatReal s.D
    refine ⟨{
      D := r.D
      scalar := r.scalar s.scalar
      F := s.F.seq r.F
      good := s.good.seq r.h
      len_eq X := (r.k.len_eq _).trans (s.len_eq X)
    }, s.good.realizesBL_seq r.h.toLocalExact r.k r.realizes, ?_⟩
    let R := UFrame.omega.repeating (evalLaw (UFrame.omega.evalLimit e))
    change ∃ _ : StarTensor R.cat, Nonempty (WindowTensor R.cat)
    exact ⟨inferInstance,⟨inferInstance⟩⟩

end OAI.CategoryTheory.Langlands
