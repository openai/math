module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
public import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Rank on torsion subobjects

For `X : R.C` torsion, use degree for the ranked lattice structure and metric on `Sb X`.
Do *not* install a `Measured` structure on all of `R.C`: this could lead to conflicting
instances!

`Complete R` requires completeness of these metrics (all torsion objects).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {X : R.C} [IsTorsion X]

instance : Ranked (Sb X) where
  rk U := R.deg U.obj
  rk_strictMono := R.deg_strictMono
  rk_sup_add_rk_inf := R.deg_sup_add_deg_inf

instance : MetricSpace (Sb X) := Ranked.metricSpace _

instance : RankMetric (Sb X) := ⟨fun _ _ => rfl⟩

theorem rk_sb (U : Sb X) : Ranked.rk U = R.deg U.obj := rfl

@[simp] theorem rk_sb_bot : Ranked.rk (⊥ : Sb X) = 0 := R.deg_bot X
@[simp] theorem rk_sb_top : Ranked.rk (⊤ : Sb X) = R.deg X := R.deg_top X

class Complete (R : Arith) : Prop where
  complete_torsion : ∀ (X : R.C) [IsTorsion X], CompleteSpace (Sb X)

attribute [instance] Complete.complete_torsion

variable [Complete R]

instance : RankCC (Sb X) := RankMetric.rankCC_of_completeSpace _

instance : CompleteLattice (Sb X) := Ranked.completeLattice _

instance : CutOK (Sb X) where
  rk_bot := rk_sb_bot

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
