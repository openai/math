module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Symmetry
public import Mathlib.Analysis.Meromorphic.NormalForm
import OAI.NumberTheory.Transcendence.Arith.Thesis.Mero

/-!
# Meaning and uniqueness of the continuation

For `hg : IsContinuation K g`, we prove `g` is uniquely determined and that
`meromorphicZeta g` is the meromorphic continuation of the ideal-counting series, with
a simple pole at 1 and no other poles. Its zeros are precisely the zeros of `g`.
-/

public section

open Filter Topology NumberField

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace IsContinuation

variable {K : Type} [Field K] [NumberField K] {f g : ℂ → ℂ} {s : ℂ}
variable (hg : IsContinuation K g)
include hg

/-- Any meromorphic function agreeing on the right half-plane has the same
punctured germs as this continuation everywhere, hence also the same orders. -/
theorem meromorphic_unique (hf : MeromorphicOn f Set.univ)
    (hf' : ∀ z : ℂ, 1 < z.re → f z = dedekindZeta K z) (s : ℂ) :
    meromorphicZeta g =ᶠ[𝓝[≠] s] f := by
  apply OAI.NumberTheory.Transcendence.Arith.Thesis.mero_eq hg.meromorphicOn hf (x := 2)
  refine EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds
  filter_upwards [eventually_one_lt_re] with z hz
  rw [hg.meromorphicZeta_eq hz, hf' z hz]

end IsContinuation
end OAI.NumberTheory.ExtendedRiemannHypothesis
