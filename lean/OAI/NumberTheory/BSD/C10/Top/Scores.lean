module

public import OAI.NumberTheory.BSD.C10.Top.Lens
public import OAI.NumberTheory.BSD.C10.Project.Film
public import OAI.NumberTheory.BSD.C10.DSL.Covariance
import OAI.NumberTheory.BSD.C10.Stage.RankTr
import OAI.NumberTheory.BSD.C10.Project.Rays
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

/-!
# Scores from film

Degree inequality (ambient):
two-sided diagonal derivative and rank variation bound.

Also a convenience lemma to make a root endpoint score witness.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.PairSeed

open ShaFiniteness Stage Filter Topology QHerm
open scoped RealInnerProductSpace

variable [DSL] {e : Engine} [e.Good] [e.N.CenterBasic] [e.N.SpreadBase]

public theorem samplesContinuous (d : PairSeed e) : d.SamplesContinuous :=
  fun {I} _ _ f _ hz => (d.root.pow I).rank_continuous hz f

variable {d : PairSeed e} {X : XSystem e d.noise.sample}
variable {M : Stage} [M.Tensor] [M.Full] {c : Carrier e.L M} {O : Outer X c}
variable {sel : X.Sel} {π : c.Profile} {I : Idx} [Nonempty I]
variable (h : d.Core)
include h

public theorem scores [O.Good] (f : O.Film π) (j : d.root.Emb (X.stage sel)) :
    d.Scores O j π where
  reg t := f.reg_start j t
  bound {I} _ {E} t i := by
    have g := hasLineDerivAt_score h d.samplesContinuous t i
    have g' := Project.hasRightDeriv_iff.mp (HasDerivAt.hasDerivWithinAt g)
    rw [← eval_e, ← inner_rankOne]
    refine le_of_forall_gt_imp_ge_of_dense fun _ hb => le_of_tendsto g' ?_
    filter_upwards [f.rate_start j t (rankOne_nonneg _) hb, self_mem_nhdsWithin] with u hu hu'
    rw [div_le_iff₀' hu', zero_add, zero_smul, zero_add]
    exact hu.le

public theorem scoreWitness {j : d.root.Emb (X.stage sel)}
    {E : e.External} {u : (c.base I E).Cut}
    (hw : ∃ t : Formula e (d.root.pow I).cfg E, O.start j t = u ∧
      ∀ Z, HasLineDerivAt ℝ (fun Z' => (d.root.pow I).rho Z' t)
        ⟪(π.D I E.lim).d u, Z⟫ 0 Z) :
    d.ScoreWitness O j π E u := by
  obtain ⟨t,r,g⟩ := hw
  refine ⟨t,r,fun i => ?_⟩
  rw [← eval_e, ← inner_rankOne]
  exact (hasLineDerivAt_score h d.samplesContinuous t i).unique (g _)

end OAI.NumberTheory.BSD.C10.PairSeed
