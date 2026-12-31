module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Listeners
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Nectar.Endowment
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Meter

/-!
# Unison qualification via Nectar

Absolute level booking fits the unary rank vacancy. At this booking the
gross tariff bid is literally the stationary salary (see
`Hanger.absolutely_salary`); the lift dial is the same arc dial.
Thus endowment gives BP credit for the bid (on chip, scaled by
inverse volume) at a cleared gadget.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter
open Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]

variable {W : Hanger g}

open Clearance
open scoped Flume Shuttles

variable [HaveLocale] [Flume] [Shuttles]
variable [∀ R : Wall.Roster, Wall.WTProgram R] [g.ValidBig]
variable {D : Daylight g.setup} {r : Wall.Reservoir}

namespace Coincidence.Meeting.Guest

variable {m : Meeting W.street} (j : m.Guest)

theorem listen (sun : W.street.Sunny)
    {c} (p : Townhall W.toAgora c)
    (hire : (p.sash j.d j.hd).Hired c)
    (serve : (p.slot j.d j.hd).Serves (c.emblem j.l))
    (enamel : ∃ B : (j.l.twilight (j.l.moon c.min)).Tables, B.Enamel c)
    {s : Shelf g j.l} (hs : s.Prepared r) (fest : s.salon.flare.Festival r)
    (endow : Nectar.Endowment g j.booking D r c) :
    j.Listener D r (p.rate W) := by
  obtain ⟨_, enamel⟩ := enamel
  obtain ⟨K, cove⟩ := j.cove sun
  refine ⟨s, hs, _, s.pantry.rate_pos D K, ?_⟩
  intro a pos n v mild
  have punch : j.booking.Punch D r s.pantry K m.b.face m.b.slot n v :=
    mild j.tint ⟨cove, hs.stock.valid⟩
  have h := endow.harvest (j.viable sun) (G := m.b.face) (fun _ => id)
    cove j.basis s.salon s.k rfl hs.stock fest pos enamel hire
    (p.warranty j.d j.hd) (p.slot j.d j.hd) serve
    (Hanger.meter_far mainU (fun _ => m.c)) j.admitted .direct
  dsimp only [Rate.claim, Rate.wage, Townhall.rate, Townhall.tariff]
  exact ⟨h.valid punch, fun u hu => h.credit punch hu⟩

end Coincidence.Meeting.Guest
end OAI.NumberTheory.Langlands.ArithmeticShtukas
