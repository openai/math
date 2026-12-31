module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Site

/-!
# Horizontal binary axis

The ordinary-coordinate input to §15–18 of Paper 2. This file is pure data.
The vertical analogue comes from toric tapes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open ArithmeticIntersections Toric

/-- Horizontal binary axis of width `w`, before any translation. -/
structure HB (R : Arith) (w : ℝ) where
  /-- Neutral bundle. -/
  E : R.Bundle
  /-- Jet packet indexed by absolute depth. Depths outside [0,w] clamp.
  Used only at sites as in Toric. -/
  pkt : Site → ℝ → E.Cut
  /-- Endomorphism projecting to an initial segment of monomials.
  Clamps outside [0,w]. -/
  head : ℝ → Mor E.gen E.gen
  /-- Rotation by a root of unity. -/
  rot : DyadRoot → Mor E.gen E.gen

variable {R : Arith} {w : ℝ} (H : HB R w)

/-- Monomial projector for [a,b]. Used only with `a ≤ b`. -/
def HB.slice (a b : ℝ) : Mor H.E.gen H.E.gen := H.head b - H.head a

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
