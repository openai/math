module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Coincidence.Meeting.Guest.Unison
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Coincidence.Rate.Interview
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Sap
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Clearance.Weather
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Chip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spiral.Doors
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.ZephyrMark
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Gadget

/-!
# Clearance to horizontal agreement

Choose a BP access point and aperture bound (i.e. Listener data) at
each guest *before* fixing a FanMap. Then for any FanMap, any
listener pair at distinct primes can be paid together with a common clearance voucher
(Weather.pair) and a common sufficiently small XP aperture. Thus
the XP measuring gadget for Unison is the same at both guests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter
open Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]

variable {W : Hanger g}

open Clearance
variable [HaveLocale] [g.ValidBig] (D : Daylight g.setup) (r : Wall.Reservoir)

namespace Coincidence
variable (w : Rate W.street)

def Meeting.Guest.Listener {m : Meeting W.street} (j : m.Guest) : Prop :=
  ∃ s : Shelf g j.l, s.Prepared r ∧
  ∃ b : ℚ, 0 < b ∧
  ∀ (a : ℚ), a ∈ Set.Ioo 0 b → ∀ (n : g.setup.FanMap) (v : W.rseat.Opals),
    Mild W.tree D r ⟨j.d, j.hd⟩ s n m.b.colors v →
    j.Quotes .direct (XP.railPath m.b.face)
      ((W.rseat.lights v _).gadget mainU m.b.face a m.i.data .direct)
      (w.claim j (n.chip j.l).val)

variable {D r w}

theorem Rate.agrees [Lab.BookLaw] [SealLaw]
    (sun : W.street.Sunny) (weather : Weather W.tree D r)
    (listen : ∀ m : Meeting W.street, ∀ j : m.Guest, j.Listener D r w)
    (sharp : ∀ m : Meeting W.street, ∀ j : m.Guest,
      j.Q.Focus (w.wage j) m.b.face m.b.face j.terrain) :
    w.Agrees where
  sharp := sharp
  pass m j k ne n := by
    obtain ⟨_, ps, b, hb, pay⟩ := listen m j
    obtain ⟨_, ps', b', hb', pay'⟩ := listen m k
    obtain ⟨v, _, ms, ms'⟩ := weather.pair
      (i := ⟨j.d, j.hd⟩) (j := ⟨k.d, k.hd⟩) ne.symm ps ps' n m.b.colors
    obtain ⟨a, ap, lt⟩ := exists_between (lt_min hb hb')
    refine ⟨_, _, n.chip_val _, n.chip_val _, ?_⟩
    exact Meeting.Guest.unison sun
      (pay a ⟨ap, lt.trans_le (min_le_left ..)⟩ n v ms)
      (pay' a ⟨ap, lt.trans_le (min_le_right ..)⟩ n v ms')

end Coincidence

namespace Townhall
open Coincidence
open scoped Flume Shuttles MotionKit

variable {D r} [Flume] [Shuttles]
variable [∀ R : Wall.Roster, Wall.WTProgram R]
variable {c : Census}

variable (W) in
abbrev rate (p : Townhall W.toAgora c) : Rate W.street :=
  ⟨fun d hd => p.tariff d hd⟩

theorem settle [MotionKit] [SealLaw] (p : Townhall W.toAgora c)
    (sun : W.street.Sunny) (weather : Weather W.tree D r)
    (listen : ∀ m : Meeting W.street, ∀ j : m.Guest, j.Listener D r (p.rate W))
    (sharp : ∀ m : Meeting W.street, ∀ j : m.Guest,
      j.Q.Focus (p.tariff j.d j.hd) m.b.face m.b.face j.terrain)
    {b : Basic F g.n g.b} (e : Spiral g W.P W.T b)
    {o} (near : (e.estate W p).NearAccounts o) :
    o.Coincides :=
  have agrees := Rate.agrees sun weather listen sharp
  (accounts (Rate.agreement b sun agrees (e.estate W p) fun _ _ => rfl) near).coincides

end Townhall
end OAI.NumberTheory.Langlands.ArithmeticShtukas
