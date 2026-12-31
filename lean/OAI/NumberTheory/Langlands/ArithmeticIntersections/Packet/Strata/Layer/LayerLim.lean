module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Layer.LayerUL
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Restr
import OAI.NumberTheory.Langlands.ULExist
import OAI.NumberTheory.Langlands.RankUL.ULHom
import OAI.NumberTheory.Langlands.RankUL.ULComplete
import OAI.NumberTheory.Langlands.RawPP.Hom.PPFactor
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Layer ultraproduct restricted to diagonal
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata.Layer

open Filter Topology
open scoped NNReal
variable {I : Type} {U : UFrame I} {S : RankPP Mat}

structure Lim (U : UFrame I) (L : I → Layer S) (M : Layer S) where
  rank (d) : RankPP.UL U (fun i => (L i d).dst) (M d).dst
  tendsto_scale (d) : Tendsto (fun i => (L i d).scale) U.f (𝓝 (M d).scale)
  sp (d) {a} (p : S.pred a) :
    (M d).sp p = (rank d).cls (fun i => (L i d).sp p)
  lift {d e : ℝ≥0} (t) (h : t + d ≤ e) {a} (p : ∀ i, (L i d).dst.pred a) :
    M.lift t h ((rank d).cls p) = (rank e).cls (fun i => (L i).lift t h (p i))

theorem exists_lim [RankQuotients.{0}] (U : UFrame I) (L : I → Layer S)
    (h : ∀ d, ∃ c, Tendsto (fun i => (L i d).scale) U.f (𝓝 c)) :
    ∃ M, Nonempty (Lim U L M) := by
  obtain ⟨T, ⟨Q⟩⟩ := (RankPP.Bdd.const U S).exists_ul
  obtain ⟨M, ⟨A⟩⟩ := Layer.exists_ul Q L h
  exact ⟨M.restr Q.diag Q.len_diag, ⟨{
    rank d := (A.wnd d).toRankUL
    tendsto_scale d := (A.wnd d).tendsto_scale
    sp d _ p := ((A.wnd d).cls_sp (fun _ => p)).symm
    lift t h _ p := (A.cls_lift t h p).symm
  }⟩⟩

namespace Lim

variable {L L' : I → Layer S} {M M' : Layer S} (A : Lim U L M)

include A

theorem complete [U.CI] (d) : (M d).dst.Complete := (A.rank d).complete

theorem tendsto_bonus (d) {a} (p q : S.pred a) :
    Tendsto (fun i => (L i d).bonus p q) U.f (𝓝 ((M d).bonus p q)) := by
  unfold RankPP.Window.bonus
  rw [A.sp, A.sp, A.sp, ← (A.rank d).cls_inf]
  exact ((A.rank d).tendsto_len _).sub ((A.rank d).tendsto_len _)

variable (B : Lim U L' M')

theorem exists_map (F : ∀ i, (L i).Hom (L' i))
    (h : ∀ i d {a} (p q : (L i d).dst.pred a),
      (L' i d).dst.len.gap (F i d p) (F i d q) ≤ (L i d).dst.len.gap p q) :
    ∃ G : M.Hom M', ∀ d {a} (p : ∀ i, (L i d).dst.pred a),
      G d ((A.rank d).cls p) = (B.rank d).cls (fun i => F i d (p i)) := by
  have step (d) : ∃ g : (M d).dst.Hom (M' d).dst, ∀ {a} (p : ∀ i, (L i d).dst.pred a),
      g ((A.rank d).cls p) = (B.rank d).cls (fun i => F i d (p i)) := by
    have hle {a} (p q : ∀ i, (L i d).dst.pred a) (le : (A.rank d).cls p ≤ (A.rank d).cls q) :
        (B.rank d).cls (fun i => F i d (p i)) ≤ (B.rank d).cls (fun i => F i d (q i)) := by
      rw [← (M' d).dst.strict.gap_nonpos]
      exact le_of_tendsto_of_tendsto ((B.rank d).tendsto_gap _ _) ((A.rank d).le_iff.mp le)
        (.of_forall fun i => h i d (p i) (q i))
    let f := (B.rank d).lift (fun i =>
      (F i d).comp (RawPP.proj (fun i => (L i d).dst.toRawPP) i))
    exact f.exists_descend (A.rank d).toHom (fun _ => (A.rank d).surj)
      (fun _ _ _ e => le_antisymm (hle _ _ e.le) (hle _ _ e.ge))
  choose g hg using step
  refine ⟨⟨g, ?_⟩, hg⟩
  intro d e t le a p
  obtain ⟨p, rfl⟩ := (A.rank d).surj p
  rw [A.lift, hg, hg, B.lift]
  exact congrArg _ (funext fun i => (F i).map_lift t le (p i))

end Lim
end Strata.Layer
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
