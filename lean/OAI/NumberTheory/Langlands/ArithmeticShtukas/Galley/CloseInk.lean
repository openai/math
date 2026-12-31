module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Ink
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Davit
import OAI.NumberTheory.Langlands.DG.IntegerStepComplete
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePrism
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.BUP.UltraClosure

/-!
# Activation of ink

Wired to upstream closures.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

section
  open DG LatticeModifications Probe

  attribute [local instance] PIT.Rollout.tools

  private theorem activate [PrismLaw] [SealLaw] [PricingAPI] [ComparisonAPI] [BUP.Law] :
      InkLaw := by
    have g {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [U.CI]
        [Serre.Available.{0}] [Db.Law] (x : Brine K S U) : x.mint.Good 1 := by
      refine ⟨⟨Db.integral x.E, ?_⟩, Db.unit_exact x.E, one_pos, ?_⟩
      · exact Db.price_step_complete U (fun i => (x.salt i).W.C)
          (fun i _ _ p hp => Stock.Sound.split (W := (x.salt i).W) p hp)
      · intro X
        rw [one_mul]
        exact Db.up_mass x.E X
    refine ⟨g, ?_⟩
    intro _ _ _ _ _ _ _ _ _ x _ _ _ _ _ _ _ _ _ o r hm
    have h := o.inked_top (g x)
    exact ⟨h.raise (g x).metal hm r, h.paid (g x).metal hm r⟩

end

open LatticeModifications in
public theorem inkLaw : InkLaw := by
  have := havePrismLaw
  have := sealLaw
  have := BUP.law_closed
  exact activate

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
