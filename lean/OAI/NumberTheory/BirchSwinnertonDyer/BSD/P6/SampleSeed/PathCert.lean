module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Upper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Symbol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.Begins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aural
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Whole
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.PathCertImpl

/-!
# Integral marking of a backed symbol

In positive shifts, an integrally backed symbol satisfying BK gets
an integral marking of the coefficient, literally recovering the
Galois data. The backing path object also supplies holomorphic tests,
for archimedean comparison on the marked extension.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
open P4

variable [HighOn] (Y : SampleSeed) (n : ℕ)

theorem pathCert (_h : 0 < n) {s : Symbol (Y.obj n)} (_W : s.Whole) (_hk : s.BK) :
    ∃ m : Marking (Y.primary n),
      (∀ p, m.Hears p (s.z p)) ∧ Hol.Begins m s.arch := by
  exact pathCert_impl Y n _h _W _hk

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
