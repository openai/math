module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Cells
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairModel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Profile

/-!
# Rf slab statistical initialization

In addition to the estimates on a `Seed`, which hold for the open program before
the final choice of its parameters, we need estimates at the parameters actually
used, which may depend on the random outcomes. These are collected here.

Here `N` is the rendering frequency, `q` the target covariance symbol,
`g` the realized noise, `F` the initial fields for the statistical evolution,
`w` the exact initial data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section

noncomputable section

open Micro Ultra

section

variable [Freq] {I : Type}
local notation "N" => Freq.N

variable [Fintype I] {K : Hy Type} [∀ [UIdx], Fintype K]
variable (q : Hy (MSym 3 I I)) (g : Family (K → ℝ))

/-- Pairing requirements on the final choice. -/
structure Passed (F : Family (Blocks I K)) : Prop where
  cov : Match q (F .a)
  ins : InsertOK (F .a) (hSingle g F)
  softHS : OBall sharp 1 (Function.uncurry (F .v1)) N⁻¹

/-- Statistical preparation of the actual data. -/
structure Hit (w : Hy (FSeq 3 I)) (F : Family (Blocks I K)) : Prop
    extends Passed q g F where
  active : Active w
  rest : ∃ j : ℝ, 0.505 < j ∧ OBall sharp (vsob j) (w - value g F) N⁻¹

end

/-- Slab evolution from statistically prepared data (Rf3–9). -/
class SlabAnalyticAPI : Prop where
  evolve [Freq] [Later] {I : Type} [Fintype I] {X : Indices}
    {P K : Hy Type} [Testable P] [∀ [UIdx], Fintype K] [Testable K]
    {s : Hy (Sys I X)} {q : Hy (Spectrum I)} {F : Family (P → Blocks I K)}
    (hs : Good s) (hq : Model s q) (hF : Seed F) (hK : ↑(Fintype.card K) ≲[poly] 1) :
    ∀ᶠ g in gauss K 1, ∀ (p : Family P) (w : Hy (FSeq 3 I)),
      Ev (vflipConj w = w) → Hit (qsum q 0) g w (F p) →
        ∃ u : Hy (ℝ → FSeq 3 I), Ev (u 0 = w) ∧ Solution s u ∧ Moments s u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
