module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Luster
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Clapper
public import OAI.NumberTheory.Langlands.Price.MultiPullAPI

/-!
# Book the stage at a glyph kiosk

An actual Book with correct plain comparisons.
The `Bill.Cast` is the kiosk borough, with `plain` set to essential
image of plain.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

open _root_.CategoryTheory DG DG.Brand Hall Carousel

open LatticeModifications Supply Galley Laureate

set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V}
    {z : Galley.Bow x} {w : Galley.Bow y}
    {F : Face} {L : Layout S}
    {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
    {p : SSP.Prize Λ g base core}
    [Db.Law] {σ : Type} {d : Unit ⊕ σ → ℕ}
open Glyph

variable (c : Crown p r d)

structure Lot where
  book : Book c.cup.venue
  b : Binder (c := c.cup) book.H

namespace Lot

variable {c : Crown p r d} (l : Lot c) (f : Leg r.pier (turret p d).toPier) (s : Stroke S)

abbrev h : Form c.cup := l.book.H

abbrev plain : l.h.cat.Obj → Prop := Echo.Plain l.book

abbrev cast : Bill.Cast := borough c f s l.h l.b l.plain

structure Glists : Prop where
  fits : l.book.Fits
  glows : Glows c f s l.h l.b

lemma obtain_lot [Price.MultiPullAPI] {f : Leg r.pier (turret p d).toPier} {s : Stroke S}
    (hc : c.cup.venue.Fits) (hb : ∀ h, ∃ b, Glows c f s h b) :
    ∃ l : Lot c, l.Glists f s := by
  obtain ⟨h⟩ := Price.MultiPullAPI.hub c.cup.u (fun _ => c.cup.d)
  obtain ⟨m,a,r,w⟩ := hc.book h
  obtain ⟨b,hb⟩ := hb h
  exact ⟨⟨⟨h,m,a,r⟩,b⟩,w,hb⟩

end Lot

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

