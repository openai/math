module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Sky
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Aura
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Admit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Room
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Booking

/-!
# Glider geometry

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

open Aero Supply Gig Regional

variable (W) {q p : Aero.Pole g W.T.K} {a : Pilot q p} {b : Spark g}
variable {w : Coord g} (z : Coord g) (L : Daylight g.setup)
variable (l : lot b a w) (pass : Pass g W.T.K MainIdx)

/-- Narrow station purchase location. -/
structure Spot (extra : List (Visit g W.T.K)) where
  hq : pass.v.d.p ∉ g.S₀
  t : AlleyTerrain (W.scope pass.v.d hq)
  buys : pass.Books W.toPallas hq mainU (z.xy.ramp MainIdx) t L (region a.v extra)
    l.sign (pigment a.v z)

variable {W z L l pass}

abbrev Spot.place {e} (s : Spot W z L l pass e) :=
  pass.book W.toPallas s.hq mainU (z.xy.ramp MainIdx) s.t

omit [Reamp] in
lemma find_spot (Y : W.YearReady) {e}
    (h : pass.Hot (slotPrice g L W.scope) mainU (region a.v e) (z.xy.ramp MainIdx)
      l.sign (pigment a.v z)) :
    Nonempty (Spot W z L l pass e) := by
  have hq : pass.v.d.p ∉ g.S₀ := by
    obtain ⟨_,_,_,_,hk⟩ := h.shot.hosts
    exact (AbsPlan.OK.visit h.shot.eligible.ok hk).good
  obtain ⟨t,h⟩ := h.books Y hq
  exact ⟨⟨hq,t,h⟩⟩

variable (W) in
abbrev appointment
    (l : lot b a w) (z : Coord g) (e : List (Visit g W.T.K))
    (d : Deck mainU) (m : (W.Rgov.script.theme MainIdx).Records) : Prop :=
  RRoom W (region a.v e) (z.xy.ramp MainIdx) d m l.sign 1

lemma ready_room {P : Profile W.Rgov} {pr}
    (h : P.Ready pr b a w) :
    appointment W h.land w P.extra {P.i.card} P.i.data :=
  let s := sight_under h.region h.apt
  ⟨h.region,s.1,h.apt.works,s.2,one_pos⟩

lemma seat_room {M : Type}
    {br : (⟨W.regSky, .direct, W.Rgov.bureau, W.Rgov.buttons⟩ : Air g W.T.K).Broker b a M}
    {t d m} (h : br.Seat t w z d m) (v : a.Valid b) :
    appointment W h.land z [] d m :=
  ⟨lot.on h.top v,h.under,h.ok,h.covers,one_pos⟩

end Glider
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
