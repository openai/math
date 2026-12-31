module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FlagCost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.FlagRep
public import OAI.NumberTheory.Langlands.UFrame.ScoreUI
import OAI.NumberTheory.Langlands.RankLimit.ScoreTightLimit
import OAI.NumberTheory.Langlands.RankLimit.ScoreWeakRep

/-! Existence of limits for flags of bounded cost, even across trimming. -/

public section

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {p : Passage U R S} {A : ∀ i, (R i).Bundle} {B : S.Bundle}

attribute [local instance] cohMid cohWide

variable [∀ i, Coherent (R i)] [Coherent S]

variable (b : Bridge p A B)

section

variable {f : ∀ i, Score (A i).Cut}

omit [Coherent S] in
theorem lift_wide {X} (hX : (p.core.wideRankLimit b.ui).HasScore f X)
    (hc : U.SBounded f ∨ ∀ᶠ i in U.f, (A i).Neutral)
    (hk : limsup (fun i => (A i).degree.lovasz (f i)) U.f ≠ ⊥) :
    ∃ Y, b.fromMid.mapScore Y = X :=
  b.lift_score X ((bot_lt_iff_ne_bot.mpr hk).trans_le (p.core.wide_lovasz _ hX hc)).ne'

theorem exists_hasScore (hf : U.SBounded f)
    (hk : limsup (fun i => (A i).degree.lovasz (f i)) U.f ≠ ⊥) :
    ∃ F, b.HasScore f F := by
  have h := (p.core.wideRankLimit b.ui).hasScore hf
  obtain ⟨Y,hY⟩ := b.lift_wide h (.inl hf) hk
  rw [← hY] at h
  exact ⟨_,hasScore_span.mpr ⟨Y,h,rfl⟩⟩

end

variable {f : ∀ i, Score2 (A i).Cut}
  (hk : liminf (fun i => (A i).degree.cost (f i)) U.f ≠ ⊤)

include hk

omit [Coherent S] in
theorem lift_wide₂
    {X : Score2 (p.s.bundle b.mid).Cut}
    (hX : (p.core.wideRankLimit b.ui).HasScore (fun i => f i) X)
    (hc : U.SBounded (fun i => (f i).toScore) ∨ ∀ᶠ i in U.f, (A i).Neutral) :
    ∃ Y, b.fromMid.mapScore2 Y = X := by
  let v i := (A i).degree.lovasz (f i)
  change liminf (-v) U.f ≠ ⊤ at hk
  rw [EReal.liminf_neg, Ne, EReal.neg_eq_top_iff] at hk
  obtain ⟨Y,hY⟩ := b.lift_wide hX hc hk
  have hl : Y.L2 := (b.fromMid.l2_mapScore_iff one_pos Y).mp (hY.symm ▸ X.l2)
  exact ⟨⟨Y,hl⟩,Score2.ext (congrArg Score.ge hY)⟩

theorem exists_hasScore₂
    (hn : ∀ᶠ i in U.f, (A i).Neutral) (hf : U.SL2Bounded 1 f) :
    ∃ F : Score2 B.Cut, b.HasScore (fun i => f i) F := by
  obtain ⟨X,hX⟩ := (p.core.wideRankLimit b.ui).exists_weakRep hf
  obtain ⟨Y,rfl⟩ := b.lift_wide₂ hk hX.hasScore (.inr hn)
  exact ⟨b.toEnd.mapScore2 Y, hasScore_span.mpr ⟨_,hX.hasScore,rfl⟩⟩

theorem exists_rep_bounded
    (hf : U.SBounded (fun i => (f i).toScore)) : ∃ F, b.Rep f F := by
  obtain ⟨X,hX⟩ := (p.core.wideRankLimit b.ui).exists_rep_bounded hf
  obtain ⟨Y,rfl⟩ := b.lift_wide₂ hk hX.hasScore (.inl hf)
  exact ⟨_,rep_span.mpr ⟨Y,hX,rfl⟩⟩

theorem exists_rep_of_tight
    (hn : ∀ᶠ i in U.f, (A i).Neutral) (hf : U.STight 1 f) :
    ∃ F, b.Rep f F := by
  obtain ⟨X,hX⟩ := (p.core.wideRankLimit b.ui).exists_rep_of_tight hf
  obtain ⟨Y,rfl⟩ := b.lift_wide₂ hk hX.hasScore (.inr hn)
  exact ⟨_,rep_span.mpr ⟨Y,hX,rfl⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge
