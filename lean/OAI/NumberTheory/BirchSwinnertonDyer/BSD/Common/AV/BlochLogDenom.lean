module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochLog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import Mathlib.NumberTheory.Padics.PadicNumbers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochBoundedImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

/-- Modulo logs of local scalars, all toric logs have finite order,
with a common annihilator at all finite places. -/
theorem AV.exists_blochLog_denom (A : AV ℚ) {ι : Type} [Finite ι] (q : ι → A.dual.pts ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ (p : Nat.Primes) (x : (A.bloch q).pts ℚ_[p]) (i : ι),
      ∃ u : ℚ_[p]ˣ, Real.log ‖(u : ℚ_[p])‖ = d • A.blochLog q (algebraMap ℚ ℚ_[p]) x i := by
  exact A.exists_blochLog_denom_impl q

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
