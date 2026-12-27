module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Weather
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Voucher

/-!
# Candidate archimedean filtration

For a primary system, we will want a complex Betti F⁰ satisfying two tests:

* **Customs**: every integral vector comes from a path label satisfying our
  truncated path filtration test (leak only within F⁰).
* **RankMatch**: dimension agrees with F⁰ at every finite prime.

(The filtration will also respect reality, not required here.)
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary

structure Candidate (A : Primary) (F : Submodule ℂ (A.obj.ι → ℂ)) : Prop where
  customs : A.obj.Customs F
  rank : A.RankMatch F

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary
