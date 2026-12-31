module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Basic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Manager
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandDefs
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Fixes.Match
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
# Absolute stationary regular appointments

Fixed plan and colors (including off-name colors for syntax).
Compare across different donors using the *same* rank seat.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Emission Couture

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend]

variable (W : Hanger g)
variable (d : Donor W.T.K) (hd : d.p ∉ g.S₀) (sd : g.setup.Strong d.p)

abbrev rseat : Solo.Seat W.toPalace where
  sys := W.rsys
  dress := W.rdress

/-- Use `g.strong d.p hd` under `ValidBig`. -/
abbrev booking : Solo.Donor W.toPalace where
  p := d.p
  e := d.eval
  l := W.scope d hd
  strong := sd

section
variable [VelocityKit.{0}] [Reamp.{0}]

variable (p : AbsPlan g W.T.K) (v : Visit g W.T.K) (B : Face)
  (X : Col → g.clock.Color)
  {y : ℕ → g.setup.QuakeShape} (t : Terrain (W.scope d hd) y)

/-- Stationary appointment syntax. -/
abbrev absolutely : Solo.Pulp W.toPalace where
  toDonor := W.booking d hd sd
  seat := W.rseat
  turn := W.visitEmb d hd
  face := B
  ask := W.Rgov.bureau.request p.acre B X
  sched := Schedule.prefab p.vista.r X
  y := y
  t := t
  offset := p.vista.r - v.l.lag d.p

lemma absolutely_patch (I : Type) :
    (W.absolutely d hd sd p v B X t).patch I = W.Rgov.rPatch (.absolute p) ⟨B, fun _ => X⟩ :=
  rfl

/-- Appointment fits the visit, using even off-palette colors. -/
structure Booked : Prop where
  ok : p.OK
  nonempty : B.Nonempty
  fits : ∀ a ∈ B, p.Fits (X a)
  mem : v ∈ p.visits
  donor : v.d = d
  bank : g.BankMatches (W.scope d hd) v X t

end

/-!
## Level visit: high with all turns zero

The plainLag terrain at *the very same color assignment X* matches,
so appointments from two level visits of a plan work on the same rank root (have
the same ask). Their offsets agree: reference volume regardless of donor.
-/

variable (p : AbsPlan g W.T.K) (B : Face) (X : Col → g.clock.Color)

lemma Booked.level
    (θ : (W.scope d hd).theta = g.frob d.F)
    (mem : Visit.high d 0 ∈ p.visits)
    (ok : p.OK) (ne : B.Nonempty) (fits : ∀ a ∈ B, p.Fits (X a)) :
    W.Booked d hd p (.high d 0) B X (g.plainLag (W.scope d hd) 0 X) := by
  refine ⟨ok, ne, fits, mem, rfl, ?_⟩
  have fix : g.Fixes (d.frobs (0 : g.d.High → ℤ)) := by
    rw [Donor.frobs_zero]
    exact Config.Fixes.one
  have e : g.clock.fold d.p (g.d.highFold 0) ∘ X = X := by
    funext a
    rw [Function.comp_apply, ClockData.fold, Lists.lag_highFold,
      Lists.highLag_zero, neg_zero, ClockData.shift_zero]
  simpa only [e] using! Config.Fixes.bankMatches (W.scope d hd) θ fix X

variable [VelocityKit.{0}] [Reamp.{0}]

abbrev levelVisit :=
  W.absolutely d hd sd p (.high d 0) B X (g.plainLag (W.scope d hd) 0 X)

lemma levelVisit_offset :
    (W.levelVisit d hd sd p B X).offset = p.vista.r := by
  change p.vista.r - g.d.highLag d.p 0 = _
  rw [Lists.highLag_zero, sub_zero]

lemma levelVisit_vol :
    (W.levelVisit d hd sd p B X).vol = g.clock.vol p.vista.r :=
  congrArg g.clock.vol (W.levelVisit_offset d hd sd p B X)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger
