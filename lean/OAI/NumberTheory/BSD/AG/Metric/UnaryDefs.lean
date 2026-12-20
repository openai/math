module

public import OAI.NumberTheory.ShaFiniteness.Section.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG

open RankCircuits RankCircuits.EC ShaFiniteness

/-- Sup norm in the canonical metric for the `n`-th power of the origin
line. The intended domain is `ShaFiniteness.Sects E 1 n`. -/
def supS (E : Geo) (n : ℕ) (w : World) (f : Pt → ℂ) : ℝ :=
  ⨆ P, feeS E 1 n w f P

end OAI.NumberTheory.BSD.AG
