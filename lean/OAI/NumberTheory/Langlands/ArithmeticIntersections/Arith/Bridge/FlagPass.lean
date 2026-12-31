module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Flag
public import OAI.NumberTheory.Langlands.ScoreDenseLimit

/-!
# Passage of flags: factoring through the middle

The bridge is built on top of a true rank limit through a span (of
rank homomorphisms). A flag passes iff it factors through the span
and passes along the rank limit.
-/

@[expose] public section

noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {p : Passage U R S} {A : ∀ i, (R i).Bundle} {B : S.Bundle}

variable (b : Bridge p A B)

/-- Left leg of span (into the wide category). -/
def fromMid : RankHom b.mid.Cut (p.s.bundle b.mid).Cut where
  toFun := p.s.g.sub
  map_sup' := p.s.exactG.sub_sup
  map_inf' := p.s.exactG.sub_inf
  map_top' := p.s.g.sub_top
  map_bot' := p.s.g.sub_bot
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := (p.s.rk_g_sub x).trans (one_mul _).symm

/-- Right leg of span (to target). -/
def toEnd : RankHom b.mid.Cut B.Cut where
  toFun x := b.right.sub (p.outMap.g.sub x)
  map_sup' _ _ := by rw [p.outMap.exactG.sub_sup, map_sup]
  map_inf' _ _ := by rw [p.outMap.exactG.sub_inf, map_inf]
  map_top' := by rw [p.outMap.g.sub_top, map_top]
  map_bot' := by rw [p.outMap.g.sub_bot, map_bot]
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := ((len _).sb_push_monic b.right.hom_monic _).trans
    ((p.outMap.rk_g_sub x).trans (one_mul _).symm)

@[simp] theorem fromMid_scale : b.fromMid.scale = 1 := rfl
@[simp] theorem toEnd_scale : b.toEnd.scale = 1 := rfl

theorem Cut_span {X Y} : b.Cut X Y ↔
    ∃ Z, b.fromMid Z = p.core.wideRankLimit b.ui X ∧ b.toEnd Z = Y := Iff.rfl

theorem cohMid : Coherent p.T := p.core.coherent
theorem cohWide : Coherent p.L := p.core.coherent_wide

attribute [local instance] cohMid cohWide

variable [∀ i, Coherent (R i)] [Coherent S]

variable {b} {f g : ∀ i, Score (A i).Cut} {F G : Score B.Cut}

theorem hasScore_span :
    b.HasScore f F ↔ ∃ H : Score b.mid.Cut,
      (p.core.wideRankLimit b.ui).HasScore f (b.fromMid.mapScore H) ∧
      b.toEnd.mapScore H = F := by
  constructor
  · intro h
    have hd : Dense {t | F.ge t ∈ Set.range b.toEnd} := by
      refine h.mono fun _ hz => ?_
      obtain ⟨Z,_,hZ⟩ := hz
      exact ⟨Z,hZ⟩
    have pos : 0 < b.toEnd.scale := one_pos
    obtain ⟨H,rfl⟩ := b.toEnd.exists_mapScore pos hd
    refine ⟨H,?_,rfl⟩
    rw [RankLimit.hasScore_iff_dense]
    refine h.mono fun t ht => ?_
    obtain ⟨Z,h₁,h₂⟩ := b.Cut_span.mp ht
    have hZ : Z = H.ge t := b.toEnd.injective pos h₂
    subst Z
    exact h₁.symm
  · rintro ⟨H,h,rfl⟩
    rw [RankLimit.hasScore_iff_dense] at h
    exact h.mono fun t ht => b.Cut_span.mpr ⟨H.ge t, ht.symm, rfl⟩

namespace HasScore

theorem unique (h : b.HasScore f F) (h' : b.HasScore f G) : F = G := by
  obtain ⟨X,hx,rfl⟩ := hasScore_span.mp h
  obtain ⟨Y,k,rfl⟩ := hasScore_span.mp h'
  have : X = Y := b.fromMid.mapScore_injective one_pos (hx.unique k)
  rw [this]

theorem le (h : b.HasScore f F) (h' : b.HasScore g G) (e : ∀ᶠ i in U.f, f i ≤ g i) :
    F ≤ G := by
  obtain ⟨X,hx,rfl⟩ := hasScore_span.mp h
  obtain ⟨Y,k,rfl⟩ := hasScore_span.mp h'
  exact b.toEnd.mapScore_mono ((b.fromMid.mapScore_le_mapScore_iff _ _ one_pos).mp (hx.le k e))

open Filter

theorem moving (h : b.HasScore f F) {t : ℝ} (e : F.gt t = F.ge t)
    {a : I → ℝ} (ha : Tendsto a U.f (𝓝 t))
    {X : ∀ i, (A i).Cut} (hX : ∀ᶠ i in U.f, (f i).gt (a i) ≤ X i ∧ X i ≤ (f i).ge (a i)) :
    b.Cut X (F.ge t) := by
  obtain ⟨H,k,rfl⟩ := hasScore_span.mp h
  rw [RankHom.gt_mapScore, RankHom.ge_mapScore] at e
  refine b.Cut_span.mpr ⟨H.ge t,le_antisymm ?_ ?_,rfl⟩
  · rw [← b.toEnd.injective one_pos e, ← RankHom.gt_mapScore]
    exact (k.lower_moving ha).trans ((p.core.wideRankLimit b.ui).mono (hX.mono fun _ h => h.1))
  · exact le_trans ((p.core.wideRankLimit b.ui).mono (hX.mono fun _ h => h.2)) (k.upper_moving ha)

theorem at_level (h : b.HasScore f F) {t : ℝ} (e : F.gt t = F.ge t) :
    b.Cut (fun i => (f i).ge t) (F.ge t) :=
  h.moving e tendsto_const_nhds (Eventually.of_forall fun _ => ⟨Score.gt_le_ge ..,le_rfl⟩)

end HasScore

theorem hasScore_iff {l : ALim U R (Map.id S)} {b : Bridge l.pass A B} :
    b.HasScore f F ↔ b.rankLimit.HasScore f F := by
  simp only [HasScore, RankLimit.hasScore_iff_dense, rankLimit_apply, cut_eq_iff]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge
