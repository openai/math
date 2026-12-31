module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.KeepsMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import OAI.NumberTheory.Langlands.AFBasic

/-!
# From local strength back to optimizer retention
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith}

theorem Bundle.payoff_ge [R.Coherent] (A : R.Bundle) (J : CutTilt A.Cut) (x : ℝ) :
    A.payoff J x ((A.degree + J.charges).hn.ge (-(J.weightSum - x))) = A.tiltSup J x := by
  obtain ⟨-,he⟩ := (A.degree + J.charges).topOpt_mem (bot_le (a := ⊤)) (J.weightSum - x)
  rw [← Degree.topOpt_univ]
  refine le_antisymm (le_iSup (A.payoff J x) _) ?_
  change (⨆ p, A.payoff J x p) ≤ _
  rw [show A.payoff J x = _ from
    (sub_sub_cancel J.weightSum x) ▸ A.payoff_charges J (J.weightSum - x), he]
  exact iSup_le fun _ => Degree.reward_le_optVal _ ⟨bot_le, le_top⟩ _

namespace Map

variable [R.Coherent] {m : Map R S} {A : R.Bundle}

theorem KeepsAt.of_payoff
    (h : ∀ (J : CutTilt A.Cut) x, ∃ p ∈ Set.range m.g.sub,
      (m.bundle A).payoff (J.refMap m.g.sub) x p =
        (m.bundle A).tiltSup (J.refMap m.g.sub) x) : m.KeepsAt A := by
  refine ⟨m.isometry_g_sub.isClosedEmbedding.isClosed_range,
    ⟨_, m.g.sub_bot⟩, ⟨_, m.g.sub_top⟩, ?_, ?_, ?_⟩
  · rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩; exact ⟨_, m.exactG.sub_sup _ _⟩
  · rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩; exact ⟨_, m.exactG.sub_inf _ _⟩
  · intro J hJ x
    obtain ⟨I,rfl⟩ := J.exists_refMap_of_range _ hJ
    exact h I x

theorem StrongAt.keepsAt (h : m.StrongAt A) (hc : m.CutExact) : m.KeepsAt A := by
  refine .of_payoff fun J x => ⟨_, ⟨(A.degree + J.charges).hn.ge (-(J.weightSum - x)),rfl⟩, ?_⟩
  rw [h, hc.payoff, A.payoff_ge]

theorem KeepsAt.of_charged [S.Coherent]
    (h : ∀ (J : CutTilt A.Cut) (t : ℝ),
      ((m.bundle A).degree + (J.refMap m.g.sub).charges).hn.ge t ∈ Set.range m.g.sub) :
    m.KeepsAt A :=
  .of_payoff fun J _ => ⟨_, h J _, Bundle.payoff_ge ..⟩

end Map
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
