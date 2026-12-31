module

public import OAI.NumberTheory.Langlands.AG.EOCharge
public import OAI.NumberTheory.Langlands.AG.FrobG
public import OAI.NumberTheory.Langlands.AG.ChargeScale

/-!
# Frobenius action on equivariant charge
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


open Space

namespace EO

variable {k : Type} [Field k] {X : Space k} {G : GD X} {s : Set X.Pt}
variable [WK.StackAPI k] (p : ℕ) [Fact p.Prime] [ZeroCast k p]

lemma Test.wk_frobG (t : Test G s) (x : WK s G.steps) :
    t.wk (WK.frobG p x) = WK.frobPull p (t.wk x) := by
  have h : t.kDiscrete (WK.frobG p x) = WK.frobG p (t.kDiscrete x) := by
    apply t.bij.1
    rw [t.pull_kDiscrete,WK.pullG_frobG,WK.pullG_frobG,t.pull_kDiscrete]
  exact (congrArg WK.forget h).trans (WK.forget_frobG ..)

variable [ChowBM k] [Biv (Space k)] [ChowCharge k] [ChargeAPI k] [ChargeScale k]
  [CycleAPI k] [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]

lemma part_charge_frobG [PerfectRing k p] (hs : IsClosed s) (i : ℤ) (x : WK s G.steps) :
    part i (charge (WK.frobG p x)) = (p : ℚ)^i • part i (charge x) := by
  apply ext
  intro t
  rw [eval_part hs,map_smul,eval_part hs,eval_charge hs,eval_charge hs,t.wk_frobG p]
  exact ChargeScale.part p (.of_closed (t.closed hs)) _ _

end EO
end OAI.NumberTheory.Langlands.AG
