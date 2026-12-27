module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Impl.EdgeCImpl
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.EdgeC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.EdgeC

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary

lemma edgeExtra_eq (A : Primary) (p : Nat.Primes) :
    A.edgeExtra p = Impl.edgeExtra A p := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary
