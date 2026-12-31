module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Ball
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.EffDefs

/-!
# Correction theorem for analytic data

For the computable example (Zd4). At a sufficiently slowly varying base
with dense linearized image, if unconstrained analytic computable approximation
is possible (of the base and of compact test pairs), then so is analytic
computable approximation satisfying the constraints exactly.

This is in the cofactor/trace-reversed variables of `Constraint`, with
Gaussian weight. Smallness of the base means its jet other than the metric
value is small. No rate or cost in the density hypothesis is needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Elementwise ContDiff
open Constraint

/-- Arbitrarily close computable analytic trial approximations without
the constraints. -/
def Trial (k : ℕ) (v : Pair) : Prop :=
  ∀ ε > 0, ∃ u : Pair, IsSymm u ∧ CBall 2 (k+2) (u - v) ε ∧ TBound embPair 0 u ∧ Eff u

def CompactApprox : Prop :=
  ∀ k v, ContDiff ℝ ∞ v → HasCompactSupport v → IsSymm v → Trial k v

/-- Computability of the lower terms on positive-determinant jets. -/
class LowerEff : Prop where
  eff : Eff (fun x : {x : Change.Jet // 0 < x.1.1.det} => Change.lower 0 x.val)

class CorrectAPI : Prop where
  /-- Effective evaluation and tube bounds imply computability of all derivatives. -/
  eff_pds : ∀ {v : Pair}, TBound embPair 0 v → Eff v → Eff (fun l => pds l v)

  correct (k : ℕ) (hk : 1 ≤ k) (M : ℝ) (hM : 0 < M) (S : Set (Mat 3 3))
      (hs : IsCompact S) (hpos : ∀ H ∈ S, H.PosDef) :
    ∃ δ > 0, ∀ v : Pair,
      (∀ x, fst v x ∈ S) →
      CBall 0 k (fst v) M →
      CBall 0 k (fun x => (snd v x, (Change.jet v x).2)) δ →
      L v + N 0 v = 0 →
      LinDense v →
      CompactApprox →
      Trial k v →
      ∀ ε > 0, ∃ w : Pair, Valid w ∧ L w + N 0 w = 0 ∧
        CBall 1 k (w - v) ε ∧ TBound embPair 0 w ∧ Eff w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana
