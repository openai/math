module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSplitAPI.LevelSplit
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContinuationCoverAPI.ContinuationAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI
public import OAI.NumberTheory.Langlands.LevelActionAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelArtin
public import OAI.NumberTheory.Langlands.BaseDescent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pricing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tails
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ClearSplitAPI

import OAI.NumberTheory.Langlands.WireSys.Scalar
import OAI.NumberTheory.Langlands.WireSys.Continue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pricing.ArithReturn
import OAI.NumberTheory.Langlands.CocyclePrebalance
import OAI.NumberTheory.Langlands.WireSys.CocycleEmb
import OAI.NumberTheory.Langlands.WireSys.EffectiveProof
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireAttain
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-!
# Scalar continuation on wires, assembly

Over the APIs from other chapters.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open MeasureTheory.Langlands

open ArithmeticIntersections Arith WireSys
open scoped Ac

attribute [local instance 90] polishSpace_of_lc

theorem ContinuationCoverAPI.of [ChargeTensorAPI] [HaveTiltTrick] [LimitsAPI] [DiagonalAPI]
    [BaseDescentAPI] [WireAttainAPI] [ClearSplitAPI]
    [SingleLevelActionAPI] [LevelAttainmentAPI] [ScalarLevelAPI] :
    ContinuationCoverAPI where
  continuation B := by
    intro _ _ G _ _ _ _ _ X p hp hd
    have h := B.descentScope
    have := WireAttainAPI.wires h
    have hs := ScalarLevelAPI.level B
    have : B.D.sub.sys.Attained := LevelAttainmentAPI.attained B _ hs
    refine scalar_continuation h.pricing (h.pricing.canCool h) hs.optimizerLaws
      effectiveTheorem WireSys.continuation ?_ X p hp hd
    intro r hr
    obtain ⟨Y, hy, u, hu⟩ := h.sample (S := B.D.sub.sys) (fun x => neutral_mass x) (haarProb G)
    obtain ⟨A, ha, e⟩ := h.2.2 r hr
    have he : B.D.sub.sys.mass ha.inN = r := (neutral_mass _).trans e
    refine ⟨Y ⊗ₒ ha.inN, by rw [mass_tensor, hy, he, one_mul], u.cyl _, ?_⟩
    rw [u.cyl_law (by rwa [he]), hu]

theorem LevelSplitAPI.of [ChargeTensorAPI] [HaveTiltTrick] [LimitsAPI] [DiagonalAPI]
    [BaseDescentAPI] [WireAttainAPI] [ClearSplitAPI]
    [SingleLevelActionAPI] [LevelAttainmentAPI] :
    LevelSplitAPI where
  splits B := by
    intro _ _ H _ _ _ _ _ m hm G _ _ _ _ _ X p hp
    have h := B.descentScope
    have := WireAttainAPI.wires h
    have := LevelAttainmentAPI.attained B _ hm
    let a := m.D.action.comp (MonoidHom.inl ..)
    have hs := hm.optimizerLaws
    have hstage : h.pricing.quoted.Stage a m.D.sub.incl := by
      refine ⟨h.pricing.canCool h, ?_, fun x t => hs.sync h.pricing (Multiplicative.ofAdd t,1) x⟩
      have hc : m.D.action.IsContinuous := hs.toAction.D_continuous
      intro X x
      exact (hc x).comp (continuous_id.prodMk continuous_const)
    obtain ⟨Y, _, v, hv⟩ := h.sample (S := m.D.sub.sys) (fun x => neutral_mass x) (haarProb G)
    obtain ⟨_,_,_,_,_,_,q,cq,he⟩ := hp.effective effectiveTheorem hv
    obtain ⟨_,_,_,_,j,_,hj,hq,_⟩ := WireSys.continuation hstage cq
    apply (he _).mpr
    rw [← hj, Emb.comp_label]
    exact ⟨_, hq.emb j⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
