module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Embark.Passage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Boarding
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Signal

/-!
# Appointment credentials even for homes widened on arrival

Use Bascule with exact booking as for departure. A narrow-era home
is thus parked against actual houses; Weather Door alerts then extend
from those houses back through the same ride.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Latitude Mountain Clearance
open Tempest

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]


  {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
  {I : Type} {U : UFrame I}

open Vice Cumulus Choreo

namespace Embark

variable (q : Embark W S h hs U)


open Emission

abbrev actualLayout (k : Mountain.Kit) : q.hut.plate.wideFilm.reel.Layout :=
  k.layout (W.highway q.d.p q.d.eval).place

abbrev Boost :=
  Service.Reader.Bascule (G := W.G S (h.next hs)) q.hut.plate q.c.drawer
    (q.c.reader q.d q.hd q.ha) (px h hs) (py h hs) q.c.U

namespace SetSail

variable {q} (s : q.SetSail)
include s

lemma radiant [Vacuum.VacuumKit] :
    Radiant q.crew.years U q.i.data (xy q.b q.ι).fy :=
  have v := visible q.b (!q.ι)
  let ⟨vol, hm, p⟩ :=
    (s.light.lights U .vert q.w).day s.pay.zone.short q.b.sub_union s.here.under
      s.here.ok v.ne (s.here.covers v)
  ⟨vol, hm.toThermal.positive v.ne, p⟩

lemma connects {k : Mountain.Kit} (fit : k.Fits) {w e}
    (t : (logbook q.ν).Time (px h hs) q.c.U q.course w e) :
    ((q.c.reader q.d q.hd q.ha).close (logbook q.ν) q.course w e).Connects
      (fun _ => eraLayout q.c k) (fun _ => q.actualLayout k) :=
  letI := q.c.can
  ((s.light.direct q.d q.hd q.ha t).adjusts
    (q.c.d.vertRoute W.routes)).connects fit.seed
      (fun _ => Room.eval_place ..) (fun _ => Room.eval_place ..)
      (fun _ _ => le_rfl) (fun _ _ => le_rfl)

open _root_.CategoryTheory DG in
omit s [HaveSun] [GenericKit] [Wires.ExtensionKit] [Serre.Available]
  [Brew] [Blend] [VelocityKit] [Reamp] in
private lemma park {C : DGCat.{0}} {E : I → DGCat} [∀ i, Stable (E i)]
    {K : BUP U E} {f : C ⟶ K.cat} {home : ℚ → Set C.Obj} {house : ∀ i, ℚ → Set (E i).Obj}
    (h : ∀ t, ∀ x ∈ home t, K.Wakes (fun i => house i t) (f.obj x)) :
    Parked K f home house :=
  fun t x hx =>
    let ⟨u, iso, good⟩ := h t x hx
    ⟨u, iso, good.mono fun _ a => ⟨_, a, ⟨CategoryTheory.Iso.refl _⟩⟩⟩


variable [TravelKit] [TicketKit] [Vacuum.VacuumKit]
variable {c : Census} {y : Townhall W.toAgora c} {d : Iris.Dealer g.setup}
    {bid : Iris.Bid}

theorem esteem (app : q.Recital y d) (boost : q.Boost)
    (contract : Contract d q.d.p q.P.D bid) :
    q.P.Esteem q.c q.b q.ι bid q.i q.w := by
  have e := s.depart app
  refine ⟨e.1, s.radiant, app.smoke s.air s.red e.2 contract, ?_⟩
  intro k hk
  apply app.alert s.air s.red e.2 contract k hk
  apply park
  intro _ _ hx
  exact Service.Reader.Bascule.arrive boost
    (timing q.d.p (px h hs) U q.c.U q.w q.ν)
    (hk.x.valid _) (hk.x.valid _) (fun ⦃_ _⦄ t => s.connects hk.x t)
    s.pay.zone.short q.b.sub_union (visible q.b q.ι).ne
    (Stem.works q.ι s.stem) (beam_pos (side q.b q.ι)) hx

end SetSail
end Embark
end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
