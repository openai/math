module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Impl.EdgeCImpl

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary

/-- The amount used in the finite-prime edge fee (at bad primes). -/
noncomputable def edgeExtra (A : Primary) (p : Nat.Primes) : ℝ := by
  exact Impl.edgeExtra A p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary
