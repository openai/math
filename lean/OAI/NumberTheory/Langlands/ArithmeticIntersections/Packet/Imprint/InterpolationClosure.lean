module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.InterpolationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.Bundle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rich
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.Fee
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Restr
import OAI.NumberTheory.Langlands.RawPP.Height.Pays.PaysRestr
import OAI.NumberTheory.Langlands.RawPP.Hom.ArrayHom

/-!
# Producing the stabilized system — closure
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
namespace Imprint

open Langlands

open Set Filter
open scoped Langlands.Ac Topology NNReal ENNReal
variable {S : Space} {a b : Mat}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable (T : Stage G ℝ S)
open Strata

private theorem rect_restr {S' : Space} (f : S'.NomEmb S) {w : S.Window} (h : w.Rect) :
    RankPP.Window.Rect (S := S'.toRawSpace) (w.restr f.toHom f.len_app) := by
  intro a b p q hpq
  change w.sp (f (S'.rect p q)) = _
  rw [RawPP.Hom.app_rect]
  exact h (f p) (f q) ((f.apart_app).mpr ((f.app_apart).mpr hpq))

variable [T2Space G]

private def book (hg : ∀ p a c, T.good p a c) (hi : T.Indisc) (E : Enrichment T) :
    Book G where
  carrier := (genuine S).space
  gauge := price T
  recover _ _ := genuine_recover _
  slot := readout T
  supports := readout_supports T
  slot_smul g p := readout_smul T p g
  union := readout_union T
  rank := readout_rank T
  full p := p.full _
  fresh j p := readout_fresh T p j
  indisc he he' _ t := readout_indisc T hi he he' t
  fee p c := readout_fee T p c (hg _ _ _)
  pane j i h := (E.pane j i h).restr (genuine S).emb (genuine S).emb.len_app
  compat h g hf := (E.compat h g hf).restr _ _ _ _ (fun _ => rfl)
  rect h b d := rect_restr (genuine S).emb (E.rect h b d)
  pays j _ _ i b d h hb :=
    RawPP.Height.Pays.restr (S := (genuine S).space.toRankPP)
      (E.pays j i b d h hb) (genuine S).emb.toHom (genuine S).emb.len_app
  early h p s t b _ hd hm := p.fill_sp _ (E.early h p.pack s t (le_max_left ..)
    (le_max_right ..) (hg _ _ _) (hg _ _ _) b hd hm)
  late h p s t b _ hd hm := p.fill_sp _ (E.late h p.pack s t (le_max_left ..)
    (le_max_right ..) (hg _ _ _) (hg _ _ _) b hd hm)

/-- Realize in a stabilized system, with slots also tied by a
length-preserving embedding back into the stage for reading ranks.
This is useful for the additional triangle formula for the energy. -/
theorem embedded (hr : T.Rich) (hi : T.Indisc) :
    ∃ (B : Book G) (F : B.carrier.NomEmb S),
      (∀ p f, F (B.slot p f) = p.fill (T.slot p.pack f)) ∧
      (∀ (j : ℝ) p f, B.gauge j (B.slot p f) =
        ENNReal.ofReal p.width * T.gauge j (T.slot p.pack f)) := by
  obtain ⟨hg, E, -⟩ := hr
  exact ⟨book T hg hi E, (genuine S).emb, fun _ _ => rfl, fun j p f => readout_price T p j f⟩

/-- If a rich stage realizes the height law, there is a stabilized system
realizing that height law. -/
theorem of_rich {h : ℝ → Profile G → ℝ≥0∞}
    (hr : T.Rich) (hi : T.Indisc)
    (hc : ∀ (j : ℝ) (p : Pack) (b : MP G ℝ)
      (_ : ∀ i ∈ b.support, i < j) (f : Profile G),
      ENNReal.ofReal p.size * T.gauge j (T.slot p (b + Finsupp.single j f)) =
        h (p.size - b.mass) f) :
    ExistsBook G h := by
  obtain ⟨B, _, _, trace⟩ := embedded T hr hi
  refine ⟨B, ?_⟩
  intro j p b hb f
  refine (trace j p (b + Finsupp.single j f)).trans ?_
  rw [← p.size_eq]
  exact hc j p.pack b hb f

end Imprint
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
