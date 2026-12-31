module

public import OAI.ArithmeticGeometry.Langlands.Adic.SharpClose
public import OAI.NumberTheory.Langlands.TiltOfCp

/-!
# The Kummer motion principle

Interface in the cyclotomic case (for P7 weighted); the annulus
case for P7 period-transfer will also use the same principle.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Adic

open NumberTheory.Langlands

variable {p : ℕ} [Fact p.Prime]

/-- θ(y ξ) for the cyclotomic generator of the Fontaine kernel. -/
def xiAt (y : Tilt p (Cp p) →+* Tilt p (Cp p)) : Cp p :=
  ∑ k ∈ Finset.range p, ((y (Tilt.epsRoot p).val).sharp) ^ k

class Motion : Prop where
  nearest {p : ℕ} [Fact p.Prime] (y : Tilt p (Cp p) →+* Tilt p (Cp p))
    (hy : ∀ x, ‖y x‖ = ‖x‖) {D : ℝ} (hD : Deep p (xiAt y) D) :
    ∃ g : Gp p, SharpClose y g D

end OAI.ArithmeticGeometry.Langlands.Adic
