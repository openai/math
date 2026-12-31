module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.PrimeHorizontal
public import OAI.NumberTheory.Langlands.WireSys.HorizontalHeight

/-! The height space associated to a prime motion. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

open ED

variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {G : Type} [Group G] [TopologicalSpace G]
variable (m : PrimeMotion P G) (s : Scalar R) (close : Bool)

abbrev scalar : Scalar (m.horiz close).R := m.D.sub.scalar s close

variable [Division]

abbrev height : Submodule ℂ s.H := m.D.sub.height s close

abbrev heightRep : HilbRep (TimeGroup G) := m.D.heightRep s close

theorem unitary_heightRep : (m.heightRep s close).Unitary := m.D.unitary_heightRep s close

end OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion
