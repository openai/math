module

public import OAI.NumberTheory.BSD.RADCOM.Cat.Length

/-!
# Strict positivity and completeness of a charge below a cut

Primitive predicates so users can state their hypotheses without
introducing local length data. Metric/valuation API in LocLen modules.
-/

@[expose] public section
noncomputable section
open Set Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet}

namespace Charge

/-- Charge defines a strict length on all subcuts of `U`. -/
def Strict (q : C.Charge) (U : C.Cut) : Prop :=
  StrictMonoOn q (Iic U)

/-- Metric completeness for a strict charge below `U`. -/
structure CompleteOn (q : C.Charge) (U : C.Cut) : Prop where
  strict : q.Strict U
  complete (a : ℕ → C.Cut) :
    (∀ n, a n ≤ U) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, q.d1 (a i) (a j) < ε) →
    ∃ x ≤ U, Tendsto (fun i ↦ q.d1 (a i) x) atTop (𝓝 0)

end Charge

end OAI.NumberTheory.BSD.RADCOM.Sheet
