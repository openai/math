module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.FlagPass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CostVisible
public import OAI.NumberTheory.Langlands.Degree.CostDefs
import OAI.NumberTheory.Langlands.RankLimit.HasScore.ScoreCostLimit
import OAI.NumberTheory.Langlands.CostPassMap

/-!
# Passing costs

Paper 1 `amb:flaglimits` for bundles. Use upper relaxation of cut degree
and convergence of total degree to bound the Lovász extension. Assume
either uniformly bounded scores or eventually neutral bundles.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter _root_.Topology

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {A : ∀ i, (R i).Bundle} [∀ i, Coherent (R i)]
  {f : ∀ i, Score (A i).Cut}

theorem ALim.wide_lovasz {T L : Arith} {s : Map T L} (l : ALim U R s)
    [Coherent L] (u : UI U A)
    {X : Score (s.bundle (l.bundle u)).Cut} (hX : (l.wideRankLimit u).HasScore f X)
    (hc : U.SBounded f ∨ ∀ᶠ i in U.f, (A i).Neutral) :
    limsup (fun i => (A i).degree.lovasz (f i)) U.f ≤ (s.bundle (l.bundle u)).degree.lovasz X := by
  let Y := s.bundle (l.bundle u)
  have hu (x) (a : EReal) (ha : Y.degree (l.wideRankLimit u x) < a) :
      ∀ᶠ i in U.f, (A i).degree (x i) < a := by
    let d i := (A i).degree (x i)
    have hd : Tendsto d U.f (𝓝 (limUnder U.f d)) := (U.ultra.map d).le_nhds_lim
    exact hd.eventually (gt_mem_nhds ((l.upper u x _ hd).trans_lt ha))
  have ht : Tendsto (fun i => (A i).degree ⊤) U.f (𝓝 (Y.degree ⊤)) := by
    have e : Y.deg = (l.bundle u).deg := s.deg_eq _
    simp only [Bundle.degree_apply, Bundle.d_top, e]
    exact EReal.tendsto_coe.mpr (l.deg u)
  rcases hc with hb | hn
  · exact hX.limsup_lovasz_le_bounded hu ht hb
  · refine hX.limsup_lovasz_le_neutral hu ht (hn.mono fun i hi => ⟨hi.nonpos,?_⟩)
    rw [Bundle.degree_apply, Bundle.d_top, hi.deg, EReal.coe_zero]

namespace Bridge

attribute [local instance] cohMid cohWide

variable {p : Passage U R S} {B : S.Bundle} (b : Bridge p A B)

omit [∀ i, Coherent (R i)] in
theorem lift_score (X : Score (p.s.bundle b.mid).Cut)
    (h : (p.s.bundle b.mid).degree.lovasz X ≠ ⊥) :
    ∃ Y, b.fromMid.mapScore Y = X := by
  apply b.fromMid.exists_mapScore one_pos
  exact dense_univ.mono fun t _ => p.s.lift_visible p.core.same b.mid _ (Bundle.visible_ge h t)

omit [∀ i, Coherent (R i)] in
theorem lovasz_fromMid (X : Score b.mid.Cut) :
    (p.s.bundle b.mid).degree.lovasz (b.fromMid.mapScore X) = b.mid.degree.lovasz X :=
  b.fromMid.lovasz_mapScore (p.core.strong.d b.mid) X

variable [Coherent S]

omit [∀ i, Coherent (R i)] in
theorem lovasz_toEnd (X : Score b.mid.Cut) :
    B.degree.lovasz (b.toEnd.mapScore X) = b.mid.degree.lovasz X :=
  b.toEnd.lovasz_mapScore b.d_right X

variable {b}

theorem HasScore.limsup_lovasz {F : Score B.Cut} (h : b.HasScore f F)
    (hc : U.SBounded f ∨ ∀ᶠ i in U.f, (A i).Neutral) :
    limsup (fun i => (A i).degree.lovasz (f i)) U.f ≤ B.degree.lovasz F := by
  obtain ⟨X,k,rfl⟩ := hasScore_span.mp h
  rw [lovasz_toEnd, ← lovasz_fromMid]
  exact p.core.wide_lovasz b.ui k hc

theorem HasScore.cost_le_liminf {g : ∀ i, Score2 (A i).Cut} {G : Score2 B.Cut}
    (h : b.HasScore (fun i => g i) G)
    (hc : U.SBounded (fun i => (g i).toScore) ∨ ∀ᶠ i in U.f, (A i).Neutral) :
    B.degree.cost G ≤ liminf (fun i => (A i).degree.cost (g i)) U.f := by
  let v i := (A i).degree.lovasz (g i)
  change -_ ≤ liminf (-v) U.f
  rw [EReal.liminf_neg, EReal.neg_le_neg_iff]
  exact h.limsup_lovasz hc

end Bridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
