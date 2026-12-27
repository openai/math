module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Profile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Lengths
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket

open Common Raw SharedCat
open scoped Formal.Lengths

variable {S : Finset Nat.Primes} (M : FRep (GalS ℚ S))
  {C : P4.Context} (D : Sheet C) (J : Finset ℝ)

/-- Formal principal cohomology, simplex grading. -/
abbrev principal (i : ℤ) : Formal.PIP C :=
  (((rational S).M M).complexYC .f D J).homology i

/-- Through compact degree `n-3`. Dividing even by spectator widths.
Used when all summands have finite length (`FinLen`), in particular
come from the ordinary category. -/
def truncated : ℝ :=
  ∑ i ∈ Finset.range (J.card - 3), (-1 : ℝ)^i * (flen (principal M D J i) / D.volume)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
