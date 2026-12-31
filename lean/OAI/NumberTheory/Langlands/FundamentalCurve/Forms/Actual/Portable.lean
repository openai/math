module

public import OAI.NumberTheory.Langlands.Base.Scalar
public import OAI.NumberTheory.Langlands.ED.Closure
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Canonical
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Reversal
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Relabel
import OAI.NumberTheory.Langlands.ED.Standard.ClosureMirror

/-!
# Scalar portability

For intrinsic statements we compare the FC realization at different bases
over the same field k. To get the *same* elliptic Points, we need to
allow an arbitrary scalar choice for K0; which needn't match the
base scalar required in framing.

We arrange compatibility with frames up to possibly reversing the
Gaussian turn (two orientations).
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open ED
open scoped ED.Standard

public theorem portable (B : Base) [B.Valid] [β : Algebra K0 B.R.k] (F : Points B.R.k → Prop)
    (spine : let _α := B.scalarAlgebra
             ∀ [B.ScalarCompat] [P : Points B.R.k] [Points.FramesAPI B.R.k]
               [Points.HeightAPI B.R.k] [Points.AccessAPI B.R.k]
               [Points.FramePull B.R.k] [Points.FrameSurj B.R.k], F P)
    (reverse : ∀ P : Points B.R.k, F P.reverse → F P) :
    F (instPoints B.R.k) := by
  let := canonicalAt_height β
  let := canonicalAt_access β
  rcases relabel β B.scalarAlgebra with h | h
  · obtain ⟨fr,pull,surj⟩ := h.1
    exact @spine B.scalarCompat (canonicalAt β) fr ‹_› ‹_› pull surj
  · obtain ⟨fr,pull,surj⟩ := h.1
    exact reverse (canonicalAt β)
      (@spine B.scalarCompat (canonicalAt β).reverse fr
        (Points.height_reverse _) (Points.access_reverse _) pull surj)

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
