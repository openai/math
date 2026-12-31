module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.FlueAPI
public import OAI.NumberTheory.Langlands.MixedProduct
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SampleAPI
public import OAI.NumberTheory.Langlands.Jensen.FlueTransfer
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Proof of marking transfer from valid flues
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking

open Arith Filter

theorem transport [FlueAPI] [EvalConvolution] [SampleAPI] [Jensen.PrimitiveWorks.{0,0}] :
    TransportAPI where
  lift := by
    intro _ _ _ _ _ _ _ _ _ br _ _ lifts hm e S V dom
    obtain ⟨s⟩ := SampleAPI.sample br e
    exact (FlueAPI.valid s).on (EvalConvolution.conv e) dom.isOpen
      ((s.proj.eventually hm).mono fun j hj => hj j.2 dom) (lifts s dom)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking
