module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Glider
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Glider.Apron
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Amber
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrise.ABI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Glider.Ballast

/-!
# Operating the glider at a single hanger

A hot campaign can find bookings, issuing the seal. Issued or transferred
to a coarser threshold, the voucher meets all requested clearance criteria.
Transfer first, then tighten the lower boundary to the upper one to get
a voucher at the new threshold. Amber motion at clearance bookings allows
the comparison.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g}

set_option backward.isDefEq.lazyProjDelta false

namespace Glider

open Emission Supply Aero Gig Regional Anchor

variable (W) (L : Daylight g.setup)
variable (b : Spark g) {q p : Aero.Pole g W.T.K} (a : Pilot q p)

/-- Authorization of an Era ration at visible lot `w` in campaign `z`. Still allows
extra visits here, as needed for comparison with primary campaigns. -/
abbrev Located (t : Fare g) (w z : Coord g) (d : Deck mainU)
    (m : W.windrose.Logs) (r : W.windrose.Portion m (Plaque g.setup)) :=
  ∃ l : lot b a w, ∃ e,
    appointment W l z e d m ∧
    ∃ s : Spot W z L l (t.pass a.v) e,
      marked W b a l z (t.pass a.v) e d m s.hq s.t r

abbrev sextant : (broker W L b a).Sextant := ⟨Located W L b a⟩

variable {W L b a}
variable {w z : Coord g} {l : lot b a w} {pass : Pass g W.T.K MainIdx}
variable {e : List (Visit g W.T.K)}

variable {P : Profile W.windrose.gov} {t : Fare g}

lemma booked (amber : AmberLaw W L)
    (h : P.Ready (broker W L b a).pr b a w) (s : Spot W w L h.land P.pass P.extra) :
    ∃ r, (broker W L b a).Issued w P r ∧
      marked W b a h.land w P.pass P.extra {P.i.card} P.i.data s.hq s.t r := by
  obtain ⟨r,v⟩ := (amber.rvenue (ready_room h) s.buys).buy
  exact ⟨r,⟨h,h.land,s.hq,s.t,s.buys,v⟩,v⟩

lemma offers
    (amber : AmberLaw W L) (year : W.YearReady) {f} (up : RUp W.Rgov f)
    (v : a.Valid b) :
    (sextant W L b a).Offers where
  supply _ _ _ _ _ seat := by
    obtain ⟨s⟩ := find_spot year (seat.sight v)
    obtain ⟨r,paid⟩ := (amber.rvenue (seat_room seat v) s.buys).buy
    exact ⟨r,seat,seat.land,[],seat_room seat v,s,paid⟩
  bought {t w P r} h ok le := by
    obtain ⟨l,hq,p,buys,paid⟩ := h.seal
    have room := ready_room h.toReady
    obtain ⟨s⟩ := find_spot year (ok.hot l h.region)
    have rise : P.pass.hi ≤ (t.pass a.v).hi :=
      Eq.trans_le h.primary (Rat.cast_le.mpr le)
    have new := amber.rtransfer room buys s.buys paid le_rfl rise le_rfl
    exact ⟨h.toSeat up ok,l,P.extra,room,s,tighten new⟩

lemma moves
    (amber : AmberLaw W L)
    {d m r w' z' d' m' r'}
    (h : (sextant W L b a).Allows t w z d m r)
    (h' : (sextant W L b a).Allows t w' z' d' m' r')
    (le : w ≤ w') (le' : z ≤ z') (sub : d ⊆ d') (ag : Theme.Agree d m m') :
    Cuisine.Tide.RiseCross W.windrose.era w.xy.shape m m'
      (tier b w t.card).Wide r r' := by
  obtain ⟨l,e,room,s,u⟩ := h.auth
  obtain ⟨l',e',room',s',u'⟩ := h'.auth
  rw [← width l]
  have rise := seat_rise h.toSeat h'.toSeat le sub ag
  intro _ _ _ _ _ wide
  exact amber.rrise s.buys s'.buys (Swatch.mono (Coord.xy_mono le') _)
    ⟨rfl,rfl,rfl,rfl⟩ rise u u' wide

open Atrise

variable [RectorAPI]

lemma clearance
    (amber : AmberLaw W L) (s : Spot W z L l pass e)
    (primary : pass.Primary)
    (le : w ≤ z)
    {d m} (room : appointment W l z e d m)
    {r : W.windrose.Portion m (Plaque g.setup)}
    (u : marked W b a l z pass e d m s.hq s.t r) :
    (broker W L b a).Clear w pass.card m r := by
  have tatt := (amber.rvenue room s.buys).tatted
  have ht : tier b w pass.card = l.sign.band 1 pass.hi := by
    unfold Pass.Primary at primary
    rw [primary,width]
  have fee : (broker W L b a).pay w = fun x => Almanac.budget
      (rate g.clock l.sign (pigment a.v z) 1 x) := by
    change stipend Anchor.area b a w = _
    rw [← narrow_fee l le]
    funext x Ω
    exact mul_comm _ _
  constructor
  · rw [ht]
    exact u.lo
  · exact u.ready
  · rw [ht,fee]
    exact u.good
  · rw [ht]
    exact u.active
  · rw [ht]
    exact u.high
  · rw [ht]
    exact RectorAPI.punch W.hall W.rdress u.ready u.good (.inl ⟨rfl,rfl⟩)
      (Choreo.etch_backs _ _ _) u.resonates tatt

theorem serves
    (amber : AmberLaw W L) (year : W.YearReady) {f} (up : RUp W.Rgov f) :
    Serves W L := by
  intro b q p a valid
  refine ⟨⟨?_,?_,sextant W L b a,offers amber year up valid,?_,
    fun _ _ _ _ _ _ _ _ _ _ _ => moves amber⟩,?_⟩
  · intro w P h
    obtain ⟨s⟩ := find_spot year h.hot
    obtain ⟨r,got,-⟩ := booked amber h s
    exact ⟨_,got⟩
  · intro w P r h
    obtain ⟨l,hq,t,buys,u⟩ := h.seal
    exact clearance amber ⟨hq,t,buys⟩ h.primary le_rfl (ready_room h.toReady) u
  · intro t w z d m r h
    obtain ⟨l,e,room,s,u⟩ := h.auth
    exact clearance amber s (t.primary _) h.le room u
  · intro w P h hq t buys
    exact booked amber h ⟨hq,t,buys⟩

end Glider
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
