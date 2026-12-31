module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Viewpoint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Load
public import OAI.NumberTheory.Langlands.BaseAmbient

/-!
# Assembling the static scalar release
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith First OrdFrame

variable [ReadoutAPI] [Avg.HubAPI] [HaveTiltTrick] [HaveCanSpec] [HaveGroupingKit]

theorem render (B : Base) [B.Regular] [Full B.R] {x : Hub B.R} {K w}
    (h : x.Works B.pal K 1 w) (bot : ⊥ ∈ K) :
    Render B x K w := by
  have : Ambient B.R :=
    HaveTiltTrick.ambient (fun n => B.prime (Infinite.natEmbedding _ n))
      (fun _ _ h => B.coprime_prime (fun e => h ((Infinite.natEmbedding _).injective e)))
  have a := B.palGood.mono (Set.subset_univ _) bot
  have r : Palettes.Ready B.pal K := ⟨bot, fun _ _ => HaveCanSpec.good _⟩
  exact ⟨a, ReadoutAPI.read a h, fun _ hi c =>
    ReadoutAPI.read a (Hub.works_atlas h r hi c)⟩

theorem viewpoint [WidthTheory] [ResonanceTheory] [OfferAPI] : Viewpoint where
  render := render
  stages B _ o T := by
    obtain ⟨M,h⟩ := OfferAPI.plan o T B
    refine ⟨M,h,?_⟩
    intro k w hw
    obtain ⟨W,rfl⟩ : ∃ W : o.Width, W.w = w := ⟨_, width_w hw.le⟩
    have hm : 0 < o.stdAxes.ρ := one_pos
    obtain ⟨X,P,hp⟩ := h.scalar k o.stdAxes W hm hw _
      (inv_pos.mpr (o.stdAxes.r_pos hm (T.K k)))
    obtain ⟨E,he,sync,hf⟩ := load h hm hw hp
    have bot : ⊥ ≤ T.K k := bot_le
    exact ⟨_, ⟨_,hm,_,rfl,_,_,_,hp,he,sync,rfl⟩, hf.toRooted,
      render B hf.works bot, fun hi => render B (hf.child hi) bot⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
