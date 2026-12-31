module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Trade
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Invoice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Excursion
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.SlotLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Ride
public import OAI.NumberTheory.Langlands.LatticeModifications.LineWalletHarp
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Scalary.ScalaryIso

/-!
# Inventory and the admissible displacement margin
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

open _root_.CategoryTheory DG DG.Brand Hall Carousel

open LatticeModifications Supply PIT Galley Podium Pelican Glyph Sweep UpperHalfPlane

set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {g : SSP.Gate a.br.W o.br.W}
    {Λ : Type} [Db.Law]
    {u : Arc e g} {p : SSP.Prize Λ g e.b.base (core r)}
    [Probe.PricingAPI] {s : ℕ → ℕ} {d : ℕ} {x y : Podium.Panel}
open Laureate Resolve

section

namespace Market

variable (X : Market u p s d x)

abbrev cup := X.crown.cup

abbrev venue := X.cup.venue

abbrev book := X.lot.book

abbrev stencil := X.arch.leftA.stencil

abbrev pass := X.crown.pass X.leg

structure Equipped : Prop extends X.Stock where
  salary : Salary X.arch.antenna X.crew
  convertible : X.crew.Convertible
  left : a.Vault X.arch.leftA
  right : o.Vault X.arch.rightA

variable {X}

lemma Stock.equip [SlotLaw] [ArchLaw] [S.Pulls] [a.U.CI] [o.U.CI] (t : X.Stock) : X.Equipped :=
  ⟨t,t.paso.salary _,t.paso.convertible _,t.paso.left_vault,t.paso.right_vault⟩

end Market

namespace Resolve
scoped instance marketA (X : Market u p s d x) : Stable X.venue.A := cupA _
scoped instance marketO (X : Market u p s d x) : Stable X.venue.O := cupO _
end Resolve

open Resolve
namespace Market
variable {X : Market u p s d x}

namespace Equipped

variable (t : X.Equipped)

include t

lemma clear : X.cup.Clear := t.prize.shines.clear

lemma fits : X.book.Fits := t.glists.fits

lemma cover : X.stencil.Covers (Lab.orthant x.F) := t.left.top.cover

lemma ready : Ready X.venue X.cup.priceP X.cup.priceC := by
  obtain ⟨f,j⟩ := t.prize.ordered
  exact ⟨menu t.clear, f,j.runs, le_of_eq j.costC, le_of_eq j.costP⟩

lemma allowance [Price.Brody] : ∃ δ > 0, Margin X.cup.priceP δ :=
  buffer t.prize.currency t.prize.halo.arrives t.cover

lemma fare [SealLaw] [Price.MultiPullAPI] :
    ∃ (z : Zone x.F) (l : Price X.book.cat.triCat),
      Stop.Fare X.book (Offer.price a z) (Offer.price o z) l := by
  refine ⟨Glyph.hue x.F I,?_⟩
  exact sale X.crew.top.left X.crew.top.right (by trivial) (by trivial) t.clear t.fits _

end Equipped
end Market

namespace Market

variable (X : Market u p s d x)

/-- The top-deck derby. -/
abbrev run (_ : Market u p s d x) := e.derby x.F (big r)

abbrev loop (v : Outfit g) := v.leg (r := X.run) X.crew.top

abbrev LoopLift := Laureate.Lift X.venue X.venue

abbrev FitsLoop (v : Outfit g) (l : X.LoopLift) : Prop :=
  Rated (c := X.cup) (c' := X.cup) (l.withLeg (X.loop v)) v.cost 0

lemma Equipped.lift_loop {X : Market u p s d x} (t : X.Equipped) {v : Outfit g}
    (hv : v.strap.Ready X.crew.top X.crew.top) : ∃ l, X.FitsLoop v l := by
  have q := v.free (r := X.run) (W := X.crew.top) hv
  have move : (v.strap (z := a.bow) (F := x.F) (L := big r)).left.wind.ν * squeeze r =
      squeeze r * 1 := by
    change 1 * _ = _
    rw [one_mul,mul_one]
  obtain ⟨l,f,k⟩ := t.prize.fleets v.strap hv 1 .refl move _ q.fund
  exact ⟨l,q.rate f k⟩

structure Dress where
  v : Outfit g
  l : X.LoopLift

namespace Dress

variable {X : Market u p s d x} (D : X.Dress)

abbrev passport := D.l.withLeg (X.loop D.v)
abbrev dye : X.dial.C ⟶ X.dial.C := DMap.mk D.passport.o

structure Paid : Prop where
  pos : 0 < D.v.cost
  ready : D.v.strap.Ready X.crew.top X.crew.top
  fits : D.passport.Fits
  rate (t : Zone x.F) : Pace (X.cup.priceC t) (X.cup.priceC t) D.v.cost D.passport.c

end Dress

lemma Equipped.dress {X : Market u p s d x} [StrapLaw] [S.Pulls] [a.U.CI] [o.U.CI]
    (t : X.Equipped) {ρ : ℝ} (pos : 0 < ρ) :
    ∃ D : X.Dress, D.Paid ∧ D.v.cost = ρ := by
  obtain ⟨v,h⟩ := Outfit.choose u.flight pos.le
  have ready := (v.clear (r := X.run) X.crew.top X.arch.antenna
    t.left.top t.right.top).ready
  obtain ⟨l,f⟩ := t.lift_loop ready
  exact ⟨⟨v,l⟩,⟨h.symm ▸ pos,ready,f.fits,f.run⟩,h⟩

end Market

end

/-!
# Cash the outfit

The dress Winch is a spectator action at positive weight.
-/

section

namespace Market.Dress

variable {X : Market u p s d x}

def spin (D : X.Dress) : D.passport.o.h ≅ D.dye.h :=
  (underlying _ _).mapIso (DMap.mkRepIso _).symm

open Emission Probe Mountain

variable [Years.SummerLaw] [PrismLaw] [SealLaw] [InkLaw] [S.Pulls] [o.U.CI]
    {D : X.Dress}

lemma Paid.scalary (pay : D.Paid) (t : X.Stock) :
    Scalary (heights X.dial) D.dye.h D.v.cost := by
  obtain ⟨_,age⟩ := Podium.Link.Air.right t.paso.seat.air
  have s := age.sweet
  have w : Bench.Thread.wt D.v.pique = D.v.cost :=
    (o.br.rank _).symm.trans (D.v.weight (r := X.run) X.crew.top)
  have pos : 0 < Bench.Thread.wt D.v.pique := w.symm ▸ pay.pos
  obtain ⟨j⟩ := Winch.Tight.dress_iso (A := o.dock x.F (big r))
    (s.actor .direct) (s.revel .direct) (s.rides .direct) _ pay.ready.right pos
  rw [← w]
  exact (s.scalary .direct D.v.pique pos (heights X.dial)).of_iso
    ((underlying _ _).mapIso j ≪≫ D.spin)

lemma Paid.wages (pay : D.Paid) (t : X.Stock) :
    X.Wages D.dye D.v.cost := by
  refine ⟨?_,pay.scalary t,?_⟩
  · intro z
    exact D.v.shows (r := X.run) (W := X.crew.top) pay.ready pay.pos
      (show (fun _ => (z : ℂ)) ∈ (Lab.orthant x.F).tube from fun _ => z.im_pos)
  · intro v w
    obtain ⟨u,⟨i⟩⟩ := D.v.fees (r := X.run) (W := X.crew.top) pay.ready v w
    exact ⟨u,⟨(D.spin.app _).symm ≪≫ i⟩⟩

end Market.Dress

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas
