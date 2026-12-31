module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.TransportProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Ink
public import OAI.NumberTheory.Langlands.Jensen.WeakOnTests
import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.JensenMarks

/-!
# Joint legality of ink by relaxed negative transfer
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Filter Jensen

namespace Gate

variable [LMS.RevalueAPI.{0}] {I : Type} {U : UFrame I}
  {A : I → Base} {B : Base} [∀ i, Full (A i).R] [Full B.R]
  [Marking.FlueAPI] [EvalConvolution] [SampleAPI] [PrimitiveWorks.{0,0}]
  [Rack.NatTransferWorks.{0,0}]

theorem ink_joint (r : Base.Relay U A B) {m : ∀ i, Marking (A i)}
    (hm : ∀ i, (m i).Joint) : Marking.Joint (ink r m) := by
  intro p e S V dom
  obtain ⟨s⟩ := SampleAPI.sample (r.prime p) e
  refine (valid_relax (Marking.FlueAPI.valid s)).on_of_test (EvalConvolution.conv e)
    dom.isOpen (g := fun j => hue (m j.1) p j.2 S V)
    (.of_forall ?_) (fun _ _ hx => hx dom s)
  intro j
  have h := hm j.1 p j.2 dom
  apply h.sampleTestOn_of_signed dom.isOpen
  rintro _ _ (hx | hx)
  · exact (h.markOn hx).signed _
  · exact hx

end Gate

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
