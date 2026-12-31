module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.FlagPass
public import OAI.NumberTheory.Langlands.RankHomGrid
public import OAI.NumberTheory.Langlands.RankLimit.ScoreRepClosed

/-! Passage of laws and strong representatives. -/

@[expose] public section

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {p : Passage U R S} {A : ∀ i, (R i).Bundle} {B : S.Bundle}

attribute [local instance] cohMid cohWide

variable [∀ i, Coherent (R i)] [Coherent S]

variable {b : Bridge p A B}

namespace HasScore

variable {f g : ∀ i, Score (A i).Cut} {F G : Score B.Cut}

theorem tendsto_law (hf : b.HasScore f F) :
    Tendsto (fun i => (f i).fLaw) U.f (𝓝 F.fLaw) := by
  obtain ⟨X,h,rfl⟩ := hasScore_span.mp hf
  have e : (b.toEnd.mapScore X).fLaw = (b.fromMid.mapScore X).fLaw := by
    apply MeasureTheory.FiniteMeasure.toMeasure_injective
    simp only [Score.toMeasure_fLaw, RankHom.law_mapScore, toEnd_scale, fromMid_scale]
  rw [e]
  simpa only [Pi.one_apply, Real.toNNReal_one, one_smul] using h.tendsto_law

theorem tendsto_pairLaw (hf : b.HasScore f F) (hg : b.HasScore g G) :
    Tendsto (fun i => (f i).fPairLaw (g i)) U.f (𝓝 (F.fPairLaw G)) := by
  obtain ⟨X,h,rfl⟩ := hasScore_span.mp hf
  obtain ⟨Y,k,rfl⟩ := hasScore_span.mp hg
  have e : (b.toEnd.mapScore X).fPairLaw (b.toEnd.mapScore Y) =
      (b.fromMid.mapScore X).fPairLaw (b.fromMid.mapScore Y) := by
    apply MeasureTheory.FiniteMeasure.toMeasure_injective
    simp only [Score.toMeasure_fPairLaw, RankHom.pairLaw_mapScore, toEnd_scale, fromMid_scale]
  rw [e]
  simpa only [Pi.one_apply, Real.toNNReal_one, one_smul] using h.tendsto_pairLaw k

end HasScore

variable {f g : ∀ i, Score2 (A i).Cut} {F G : Score2 B.Cut}

theorem rep_span :
    b.Rep f F ↔ ∃ X : Score2 b.mid.Cut,
      (p.core.wideRankLimit b.ui).Rep f (b.fromMid.mapScore2 X) ∧ b.toEnd.mapScore2 X = F := by
  have e (X : Score2 b.mid.Cut) :
      (b.fromMid.mapScore2 X).pair (b.fromMid.mapScore2 X) =
      (b.toEnd.mapScore2 X).pair (b.toEnd.mapScore2 X) := by
    simp only [RankHom.toScore_mapScore2, RankHom.pair_mapScore, fromMid_scale, toEnd_scale]
  constructor
  · intro h
    obtain ⟨H,k,he⟩ := hasScore_span.mp h.hasScore
    have l2 : H.L2 := (b.toEnd.l2_mapScore_iff one_pos H).mp (he.symm ▸ F.l2)
    let X : Score2 b.mid.Cut := ⟨H,l2⟩
    have hX : b.toEnd.mapScore2 X = F := Score2.ext (congrArg Score.ge he)
    refine ⟨X, ⟨k,?_⟩, hX⟩
    rw [e, hX]
    simp only [Pi.one_apply, one_mul]
    exact h.moment
  · rintro ⟨X,h,rfl⟩
    refine ⟨hasScore_span.mpr ⟨_,h.hasScore,rfl⟩,?_⟩
    rw [← e]
    simpa only [Pi.one_apply, one_mul] using h.moment

theorem Rep.unique (h : b.Rep f F) (k : b.Rep f G) : F = G :=
  Score2.ext (congrArg Score.ge (h.hasScore.unique k.hasScore))

theorem Rep.tendsto_dist (hf : b.Rep f F) (hg : b.Rep g G) :
    Tendsto (fun i => dist (f i) (g i)) U.f (𝓝 (dist F G)) := by
  obtain ⟨X,h,rfl⟩ := rep_span.mp hf
  obtain ⟨Y,k,rfl⟩ := rep_span.mp hg
  have e : dist (b.toEnd.mapScore2 X) (b.toEnd.mapScore2 Y) =
      dist (b.fromMid.mapScore2 X) (b.fromMid.mapScore2 Y) := by
    change (b.toEnd.mapScore X).d2 (b.toEnd.mapScore Y) =
      (b.fromMid.mapScore X).d2 (b.fromMid.mapScore Y)
    rw [RankHom.d2_mapScore, RankHom.d2_mapScore, toEnd_scale, fromMid_scale]
  rw [e]
  simpa only [Pi.one_apply, Real.sqrt_one, one_mul] using h.tendsto_dist k

theorem rep_iff {l : ALim U R (Map.id S)} {b : Bridge l.pass A B} :
    b.Rep f F ↔ b.rankLimit.Rep f F := by
  constructor
  · intro h
    refine ⟨hasScore_iff.mp h.hasScore,?_⟩
    simp only [Pi.one_apply, one_mul]
    exact h.moment
  · intro h
    refine ⟨hasScore_iff.mpr h.hasScore,?_⟩
    simpa only [Pi.one_apply, one_mul] using h.moment

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge
