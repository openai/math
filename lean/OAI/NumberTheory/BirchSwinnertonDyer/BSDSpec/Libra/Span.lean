module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Grain

/-!
# Page pair

For the arithmetic-only statements all that's needed of a pair of
stages is certain integral data. Separate validation on the archive
will say precisely what these objects and arrows mean, and control
their gauges. No archive data is needed to state the arithmetic
equations (beyond match predicates to identify tests).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra
open CategoryTheory BSDSpec Laurent Ports

variable {P : Plaza} {L : Alphabet P}

/-- For every sufficiently high pole bound n on the reel at 2:
page at low level → page at high level.
Also the inclusions with growing n (only needed at high level). -/
structure Span (B : Board L ℝ) where
  N : ℕ
  lo {n : ℕ} (h : N ≤ n) : Grain B
  hi {n : ℕ} (h : N ≤ n) : Grain B
  asc {n : ℕ} (h : N ≤ n) : (lo h).Map (hi h)
  inc {m n : ℕ} (h : N ≤ m) (g : m ≤ n) : (hi h).Map (hi (h.trans g))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra
