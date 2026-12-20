module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Base
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.Bundle
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lie

/-!
# Volume

The Lie Euler characteristic and the intermediate volume (for incomplete
Euler products). Rational values.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Base

/-- Euler characteristic of the Lie bundle. -/
def lieEuler (B : Base) (G : AGp B.X) [Smooth G.alg.π] : ℤ :=
  G.lieBundle.euler B.π

/-- Special fiber points, divided by the size of Lie. -/
def localVolume (B : Base) (G : AGp B.X) (v : B.V) : ℚ :=
  (Nat.card (G.pt v.pt) : ℚ) / Nat.card (G.Lie v.pt)

/-- Used with an open window whose boundary is `ends`. -/
def volume (B : Base) (G : AGp B.X) [Smooth G.alg.π] (ends : Finset B.V) : ℚ :=
  (B.q : ℚ) ^ (B.lieEuler G) * ∏ v ∈ ends, B.localVolume G v

end OAI.AlgebraicGeometry.FunctionFieldBSD.Base
