module

public import OAI.NumberTheory.Langlands.BlochKato.World.FeeAt
import OAI.NumberTheory.Langlands.BlochKato.Square.Triangle
import OAI.NumberTheory.Langlands.BlochKato.Stitches.LiftTri
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Chart.ChartReindex

/-!
# Ticket-taking
-/

public section


namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticIntersections.Packet Square

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {S : Space} {ι : Type}

lemma Square.stitchFacts (A : Slots G ι S) : StitchFacts A where
  absorbs := absorbs _
  box P
  | false => P.box_v A
  | true => rfl
  tri P
  | false, _, h => (P.triAge_compact A h).symm
  | true, f, h => by
    change P.swap.tri A f.check.toProfile = _
    rw [← P.swap.triAge_compact A h.check, Post.swap_triAge]
    simp
end OAI.NumberTheory.Langlands.BlochKato

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {n : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C n B E r s)


namespace Booth

open Square _root_.Filter Fam.Model
variable {W} [Square.Gated W.fresh.space]
  {T : Surface (C.G n)} (H : W.Booth T)
  {l : Stitches (C.G n) W.Ext}

private lemma ticket_ell (hl : l.Valid) :
    ∀ᶠ q in Pack.outward, ∀ᶠ p in Pack.outward,
      (H.F.ell (wp false q.size p.size) (H.exhibit l).val ⊥).toReal =
        (W.slots.box p.chart q.chart).size (W.slots.box p.chart q.chart).hi -
          W.ticket q p l := by
  obtain ⟨u,hu,bu⟩ := l.exists_based W.standardExt
  filter_upwards [Pack.fresh_outward hu] with q hq
  filter_upwards [Pack.fresh_outward hu,
    Pack.fresh_outward (.of_finite (Set.finite_singleton q.wire))] with p hp hne
  let P : Post (C.G n) Early := Post.pair q.chart p.chart (Ne.symm hne)
  have ew : P.w = wp false q.size p.size := by
    funext i
    cases i <;> simp [P,Post.w,wp]
  have d : Disjoint P.wires u := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩
    cases i
    · exact hq
    · exact hp
  have hx : Apart P (H.exhibit l).val :=
    ⟨_,_,.of_finite (Set.finite_range _),hu,P.supports,bu.model _ _,d⟩
  have le0 : (H.exhibit l).val ≤ H.F.scalar 0 := by
    rw [← Fam.val_free,← Fam.Model.le_def]; exact l.le_free _ _
  rw [← ew,H.viewer.ell_box hx le0,exhibit,
    hl.eval _ _ (stitchFacts _) hu d bu false, ← P.box_v]
  have lift := l.tri_cost_lift W.fresh.emb W.map_slots H.stagePayload.toGenerated
    Subtype.val_injective (P := p.chart) (Q := q.chart) hne false
  rw [Chart.reindex_chart,Chart.reindex_chart] at lift
  exact congrArg₂ (·-·) rfl lift

lemma takes : H.Takes := by
  intro l l' hl hl'
  filter_upwards [H.ticket_ell hl, H.ticket_ell hl'] with q h h'
  filter_upwards [h,h'] with p hp hp'
  rw [cash,hp,hp']
  abel

end Booth
end OAI.NumberTheory.Langlands.BlochKato.World
