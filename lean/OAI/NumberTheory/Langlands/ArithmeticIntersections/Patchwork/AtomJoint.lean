module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Camera.SampleAtom
import OAI.NumberTheory.Langlands.AtomTame
import OAI.NumberTheory.Langlands.Tilt.TiltClosed
public import OAI.NumberTheory.Langlands.Jensen.PrimitiveWorks.Primitive

/-! # Joint Jensen for camera atoms via sample tests -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

open Measurements Jensen

theorem mkAtomAPI [Literal.Helpers] [Template.BillInterpolation]
    [PrimitiveWorks.{0,0}] : AtomAPI where
  joint hc R _ ht _ hv hs := Camera.joint_of_global hv fun _ i h =>
    PrimitiveWorks.on R.convolution h (Camera.IsAtom.tame hc h) (Camera.IsAtom.harm h)
      (Camera.sample_test hc ht h (i.trans hs))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork
