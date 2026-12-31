module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.FlagPass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProfitUI
import OAI.NumberTheory.Langlands.Degree.HN
import OAI.NumberTheory.Langlands.Degree.DegreeProfit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.RankLimit.HasScore.ScoreLimitOps
public import OAI.NumberTheory.Langlands.Score.SbScore

/-!
# Passage: HN score through a bridge

P1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith


open Filter _root_.Topology

namespace Bridge

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  [∀ i, Coherent (R i)] [Coherent S]
  {p : Passage U R S} {A : ∀ i, (R i).Bundle} {B : S.Bundle}

theorem hasScore_hn (b : Bridge p A B) :
    b.HasScore (fun i => (A i).hn) B.hn := by
  apply B.hn.dense_gt_eq_ge.mono
  rintro t (e : B.hn.gt t = _)
  let X := fun i => (A i).hn.ge t
  have hd {r} (hr : Tendsto (fun i => rk (X i)) U.f (𝓝 r)) :
      Tendsto (fun i => (A i).d (X i)) U.f (𝓝 ↑(B.degree.profit t + t*r)) := by
    refine (EReal.tendsto_coe.mpr
      ((b.tendsto_profit tendsto_const_nhds).add (hr.const_mul t))).congr fun i => ?_
    rw [EReal.coe_add, ← Degree.net_hn_ge, Degree.net, EReal.sub_add_cancel]
    exact Bundle.degree_apply ..
  have tw := hd (p.core.tendsto_rk_wide b.ui X)
  obtain ⟨Y,h⟩ := b.exists_Cut_of_tight (tight_of_bdd X (_-1)
    (tw.eventually_const_le (EReal.coe_lt_coe (sub_one_lt _))))
  have opt : B.degree.IsOpt t Y := by
    apply le_antisymm (Degree.net_le_profit ..)
    rw [Degree.net, Bundle.degree_apply, EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
      ← EReal.coe_add]
    exact h.upper (hd h.tendsto_rk)
  have eq := opt.hn_gt_le
  rw [e] at eq
  change b.Cut X (B.degree.hn.ge t)
  exact opt.le_hn_ge.antisymm eq ▸ h

attribute [local instance] cohMid cohWide

theorem hasScore_zero (b : Bridge p A B) : b.HasScore (fun _ => 0) 0 := by
  rw [hasScore_span]
  exact ⟨0, by rw [RankHom.mapScore_zero]; exact RankLimit.hasScore_zero _, RankHom.mapScore_zero _⟩

namespace HasScore

variable {b : Bridge p A B} {f : ∀ i, Score (A i).Cut} {F : Score B.Cut}

theorem scale (hf : b.HasScore f F) {t a} (ht : Tendsto t U.f (𝓝 a)) :
    b.HasScore (fun i => (f i).scale (t i)) (F.scale a) := by
  rw [hasScore_span] at hf ⊢
  obtain ⟨X,h,rfl⟩ := hf
  exact ⟨_, by rw [RankHom.mapScore_scale]; exact h.scale ht, RankHom.mapScore_scale ..⟩

theorem add {g G} (hf : b.HasScore f F) (hg : b.HasScore g G) :
    b.HasScore (fun i => f i + g i) (F + G) := by
  rw [hasScore_span] at hf hg ⊢
  obtain ⟨X,h,rfl⟩ := hf
  obtain ⟨Y,k,rfl⟩ := hg
  exact ⟨_, by rw [RankHom.mapScore_add]; exact h.add k, RankHom.mapScore_add ..⟩

theorem via_hom (hf : b.HasScore f F)
    {A' B'} (b' : Bridge p A' B') (k : ∀ i, RankHom (A i).Cut (A' i).Cut)
    (K : RankHom B.Cut B'.Cut)
    (h : ∀ {x y}, b.Cut x y → b'.Cut (fun i => k i (x i)) (K y)) :
    b'.HasScore (fun i => (k i).mapScore (f i)) (K.mapScore F) := by
  apply Dense.mono _ hf
  intro t ht
  simpa only [Set.mem_ofPred_eq, RankHom.ge_mapScore] using h ht

theorem tensor {A' B'} {d : Bridge p A' B'} {g G}
    (hf : b.HasScore f F) (hg : d.HasScore g G) :
    (b.tensor d).HasScore (fun i => (f i).tensor (g i)) (F.tensor G) := by
  unfold Score.tensor IndepPair.tensor
  apply add
  · exact hf.via_hom _ _ _ (fun hx => by
      simpa only [Sb.tensor_top] using! hx.tensor d.Cut_top)
  · exact hg.via_hom _ _ _ (fun hx => by
      simpa only [Sb.top_tensor] using! b.Cut_top.tensor hx)

end HasScore
end Bridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
