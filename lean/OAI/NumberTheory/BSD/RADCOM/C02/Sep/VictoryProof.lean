module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Victory
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Panel
public import OAI.NumberTheory.HeckeWeil.T.GetsAPI
public import OAI.NumberTheory.HeckeWeil.T.WidthAPI
public import OAI.NumberTheory.HeckeWeil.T.ScoreAPI
public import OAI.NumberTheory.HeckeWeil.T.VolAPI
import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Turn
import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Cube
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Basic
import OAI.NumberTheory.BSD.RADCOM.C02.Print.PaintDistance

/-!
# Assembly through panels

Choose tags for accepted requests, and (given a direction) decorate
at the corresponding heights on the perpendicular. Use one panel
per request, setting its box for contact.

Assume book contact shadowing the ordinary volumes for some cold price,
and a printer tested with a matching shortening tower. By a rigid motion
we realize book input ordinary volumes (including powers on larger pure
layouts) as ordinary volumes in a fare. Pull back the book formula for
distance; this lets us apply the panel wins theorem.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open OAI.NumberTheory.HeckeWeil G T Stamp Print
open scoped Classical

public theorem victoryAPI [PanelAPI] [SegmentAPI]
    [GetsAPI] [WidthAPI] [ScoreAPI] [VolAPI] : VictoryAPI where
  victory := by
    obtain ⟨N,h⟩ := PanelAPI.panels
    let τ := {q : Request // N q.p ≤ q.D}
    refine ⟨N, τ, fun d hd => ?_⟩
    let D : Decor τ := {
      alpha := fun t => Fin t.val.D
      site := fun t => across d (height t.val.D)
      dir := d
      unit := hd
    }
    have card (t : τ) : Fintype.card (D.Let (.one t)) = t.val.D :=
      (Fintype.card_congr (Equiv.funUnique Unit (Fin t.val.D))).trans (Fintype.card_fin _)
    choose p hp using fun t : τ => h t.val t.property _ (card t)
    let c : Contact D :=
      ⟨fun t => (p t).i, fun t => (p t).P, fun t => (p t).good⟩
    refine ⟨D, c, rfl, Subtype.val, fun q hq => ⟨⟨q,hq⟩,rfl⟩, fun t => ?_⟩
    intro cold b sharp I _ K _ _ S F _ _ _ s r P hk hm ht
    obtain ⟨f,hf,price⟩ := turn (t := t) P hk (height_pos t.val.ge) rfl
    have sound := Printer.paint_sound hm ht fun L => by
      apply (Money.cast_inj (U := s.u)).mp
      rw [map_add, ← hm.tax 1, ← hm.tax 1, Hand.tax_append]
    refine Panel.wins sound ?_ (hp t f hf) ?_
    · intro L mono i x hx
      rw [b.weigh_good _ _ hx]
      exact (price ⟨L,i,x,hx⟩ mono).symm.le.trans (sharp.dominates _)
    · rw [b.weigh_good _ _ (p t).good]
      exact (price (c.rc t) (fun _ => rfl)).symm.trans (sharp.contact _)

end OAI.NumberTheory.BSD.RADCOM.Sep
