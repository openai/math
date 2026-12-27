module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Certificate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Rep.Cert.Law
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Criterion

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Rectangular integral scalar
-/

namespace BSD.P2.Realization

variable (R : Realization) [R.World]

/-- Integral frame on rectangles. -/
abbrev frameRect : Scalar (RectLayout ℝ Seam R.ref) R.plot R.palette :=
  R.cert.rectangular Seam

theorem rectLaw : Rect.RectLaw R.frameRect.toScalarCore :=
  R.cert.law Seam

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
