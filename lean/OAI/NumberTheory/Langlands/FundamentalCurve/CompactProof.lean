module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.CompactLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.GaloisAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Splitting
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Projection
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSC.SC
public import OAI.CategoryTheory.Langlands.WitnessAPI.WitnessAPI
import OAI.NumberTheory.Langlands.WireSys.RightAct.IntervalClassificationBuild
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.WireSys.RightAct.ActClosed
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Open-subgroup classification via absolute splitting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory.Langlands

open scoped Ac

open ArithmeticIntersections


open Tower WireSys

theorem productCompactAPI [ProductLawsAPI] [ProductGaloisAPI] [ProductSplittingAPI] [HaveSC]
    [Transverse.BaseStrongAPI] [Transverse.BaseTailsAPI] [WitnessAPI]
    [HasWireExtensions.{0}] : ProductCompactAPI where
  classification T _ J _ H h := by
    let a := T.compactAct H
    have ha : a.IsContinuous :=
      ((T.action_continuous J).comp (f := (T.fiberIn J).toMonoidHom)
        (T.fiberIn J).continuous).comp continuous_subtype_val
    have hi : Function.Injective a.act := by
      let f (x : H) : Shuffle T.Z J := ⟨T.fiberIn J x.val, .refl _⟩
      have e (x) : (T.dance J).act (f x) = a.act x := by
        change (T.reindex (.refl J)).comp (a.act x) = _
        rw [reindex_refl, Emb.id_comp]
      intro x y hxy
      rw [← e, ← e] at hxy
      have eq := (ProductGaloisAPI.laws T J).faithful hxy
      exact Subtype.ext (funext fun j => congrArg (fun z => (z.move j).2) eq)
    have := isCompact_iff_compactSpace.mp (H.isClosed_of_isOpen h).isCompact
    have : SecondCountableTopology H :=
      Topology.IsEmbedding.subtypeVal.secondCountableTopology
    have := (a.attainClosed_fix Set.univ).attained
    have := targets_transverse (Emb.id (T.prod J))
    obtain ⟨X,hx,m,_,hm⟩ := WitnessAPI.regular (T.tails J) a ha hi
    have cv : a.Covariant m := ⟨hx.symm ▸ zero_lt_one,hm⟩
    exact ⟨RightAct.intervalClassification (T.transverse J) (Emb.range_incl _) ha (T.allSplit J) cv,
      T.compactFix_finite H h, T.compactFix_lie H h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
