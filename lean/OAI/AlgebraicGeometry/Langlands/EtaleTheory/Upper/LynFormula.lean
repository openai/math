module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Good
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Plane
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ClockGF

/-! Input: trace formula with endomorphism twist on P¹ over a finite field. -/

set_option autoImplicit false

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper

public class LynFormula : Prop where
  formula (s : Disk) {ℓ : ℕ} [Fact ℓ.Prime] (ne : ℓ ≠ s.p)
    (A : Adic ℓ etale s.line) (good : A.Good) (f : A.Hom A) :
    s.x_fixed.clock.Equation s.proj A f

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
