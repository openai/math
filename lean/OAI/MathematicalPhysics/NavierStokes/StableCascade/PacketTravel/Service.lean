module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketTravel.Cradle
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.NominalLaunch.Input
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Definition
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Interval

/-!
# Booking service: the velocity specifications

ToMain: fixed once and for all. Side: fixed after choosing a
diagnostic; during the aperture we have a compatible chart on
the whole region. Regimes switch according to the clock.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.PacketTravel

open Analysis.AsymptoticField HarmonicTransfer TwoRegionControl Transfer Program Set Metric
open scoped FastCol

variable [Scale]

/-! ## Clock

Appointments in two calendars. Each switch is dated exactly
in Hyper. The corresponding closed slot in Col is where the CW
and return estimates apply. Hyper times to either side of the switch
can still have the *same* Col date.
-/

/-- Return regime switch (Clock). -/
def back [p : Params] : Hyper ℝ := 0.30 + 4 * Hyper.mk (scalePower (-(p.S 185)))

namespace Booking

open HarmonicTransfer.Guard (sStart sEnd dStart)

variable {a b c : Hyper ℝ} {x y z : 𝓡}

structure Dates (a b : Hyper ℝ) (x y : 𝓡) : Prop where
  left : a.ProjectsTo x
  right : b.ProjectsTo y
  lt : x < y

theorem Dates.trans (d : Dates a b x y) (d' : Dates b c y z) : Dates a c x z :=
  ⟨d.left, d'.right, d.lt.trans d'.lt⟩

theorem Dates.slot (d : Dates a b x y) : a < b :=
  d.left.lt d.right d.lt

theorem Dates.mem (d : Dates a b x y) {t} (ht : t ∈ Icc a b) : t.col ∈ Icc x y :=
  let h := (d.left.moderate.between d.right.moderate ht.1 ht.2).represents
  ⟨d.left.le h ht.1, h.le d.right ht.2⟩

theorem Dates.active (d : Dates a b x y) {t} (ht : t ∈ Ico a b) : t.col ∈ Icc x y :=
  d.mem (Ico_subset_Icc_self ht)

abbrev dep (l : Leg) := Hyper.std l.start
abbrev arr (l : Leg) := Hyper.std l.stop

theorem dates_load : Dates (dep .sail) 0.07 Guard.sEnd tLoad := by
  rw [dep, Leg.start, Hyper.std_ofScientific]
  exact ⟨Hyper.projectsTo_ofScientific .., Hyper.projectsTo_ofScientific ..,
    Guard.sEnd_lt_load⟩

theorem dates_turn : Dates 0.07 0.1 tLoad tTurn :=
  ⟨dates_load.right, Hyper.projectsTo_ofScientific .., watch.load_turn⟩

theorem dates_land : Dates 0.1 (arr .sail) tTurn Guard.dStart := by
  rw [arr, Leg.stop, Hyper.std_ofScientific]
  exact ⟨dates_turn.right, Hyper.projectsTo_ofScientific .., Guard.turn_lt_dStart⟩

theorem dates_sail : Dates (dep .sail) (arr .sail) Guard.sEnd Guard.dStart :=
  (dates_load.trans dates_turn).trans dates_land

theorem dates_child : Dates (dep .arrive) 0.009 0 tEnter := by
  rw [dep, Leg.start]
  refine ⟨?_, Hyper.projectsTo_ofScientific .., enter_pos⟩
  exact Hyper.projectsTo_mk.mpr Represents.zero

theorem dates_gap : Dates 0.009 0.015 tEnter tGap :=
  ⟨dates_child.right, Hyper.projectsTo_ofScientific .., enter_lt_unpack.trans unpack_lt_gap⟩

theorem dates_dock : Dates 0.015 (arr .arrive) tGap Guard.sStart := by
  rw [arr, Leg.stop, Hyper.std_ofScientific]
  exact ⟨dates_gap.right, Hyper.projectsTo_ofScientific .., Guard.gap_lt_sStart⟩

theorem dates_arrive : Dates (dep .arrive) (arr .arrive) 0 Guard.sStart :=
  (dates_child.trans dates_gap).trans dates_dock

variable [Params]

theorem dates_back : Dates (dep .issue) back Guard.dStart tBack := by
  refine ⟨dates_land.right, ?_, Guard.dStart_lt_back⟩
  rw [sub_eq_iff_eq_add'.mp back_sub_reset, tReset, apTime, power, ← cpowN_neg]
  exact (Hyper.projectsTo_ofScientific ..).add ((Hyper.projectsTo_ofNat 4).mul
    (Hyper.projectsTo_mk.mpr (represents_cpowN _)))

theorem dates_parent : Dates back (arr .issue) tBack 1 :=
  ⟨dates_back.right, Hyper.projectsTo_mk.mpr Represents.one, watch.back_one⟩

theorem dates_issue : Dates (dep .issue) (arr .issue) Guard.dStart 1 :=
  dates_back.trans dates_parent

theorem dates_shear : Dates 0.1 back tTurn tBack :=
  dates_land.trans dates_back

end Booking

section
open Guard Return

variable [p : Params] [NominalLaunch.Main]

structure BeaconCrossing (F : TwoRegionControl.Wind) : Prop where
  crosses : Rides (Icc tTurn dStart) (abroad none) (fee 300)
    (fun t => VJet.ceval (NominalLaunch.Main.pulse t)) F
  loops : ∀ x ∈ abroad none, F tTurn x = x ∧ F dStart x = x
  loc : ∀ t ∈ Icc tTurn dStart, ∀ x ∈ abroad none, ‖F t x‖ ≤ e 237
  co : ∀ t ∈ Icc tTurn dStart, ∀ x ∈ abroad none, ∀ y ∈ abroad none,
    ‖x - y‖ ≤ fee 300 * ‖F t x - F t y‖

class CanCross : Prop where
  crossing : ∃ F, BeaconCrossing F

end

/-! ## Service contract -/

variable [p : Params] [Capacity]

/-- Aim for ToMain independent of diagnosis. -/
class DirectSailed [Direct] [Commission] : Prop where
  price {b a} : Breeze b → a ∈ anchorBox →
    ∀ t ∈ Leg.toMain.active, ∀ s ∈ abroad none,
      ‖Direct.ticket.vel t s - command (Commission.rule.respond b a) t.col
        (Direct.ticket.pos t s)‖ ≤ Real.exp (-(p.B 1030))

/-- Aim during the To-Side trip and the return. -/
structure Tickets.Sailed (T : Tickets)
    (u : Wave degree) (b v w : Wind) (c : Return.Chart) : Prop where
  command_in (i s) (hs : s ∈ abroad (some i)) (t) (ht : t ∈ Leg.arrive.active)
      (late : 0.009 ≤ t) :
    (T.side .arrive i).vel t s = command u t.col ((T.side .arrive i).pos t s)
  command_out (i s) (hs : s ∈ abroad (some i)) (t) (ht : t ∈ Leg.sail.active)
      (early : t < 0.1) :
    (T.side .sail i).vel t s = command u t.col ((T.side .sail i).pos t s)
  shear (l) (hl : l = .sail ∨ l = .issue)
      (i s) (hs : s ∈ abroad (some i)) (t) (ht : t ∈ l.active)
      (date : t ∈ Ico 0.1 back) :
    (T.side l i).vel t s = blown u b t.col ((T.side l i).pos t s)
  shear_loc (l) (hl : l = .sail ∨ l = .issue)
      (i s) (hs : s ∈ abroad (some i)) (t) (ht : t ∈ l.full)
      (date : t.col ∈ Icc tTurn tBack) :
    ‖toSide ((T.side l i).pos t s)‖ ≤ wi 0.01
  parent (i s) (hs : s ∈ abroad (some i)) (t) (ht : t ∈ Leg.issue.active)
      (late : back ≤ t) :
    (T.side .issue i).vel t s = v t.col ((T.side .issue i).pos t s)
  child (i s) (hs : s ∈ abroad (some i)) (t) (ht : t ∈ Leg.arrive.active)
      (early : t < 0.009) :
    (T.side .arrive i).vel t s = w t.col ((T.side .arrive i).pos t s)
  cove (i s) (hs : s ∈ abroad (some i)) :
    ∃ z ∈ coveBall,
      (∀ t ∈ Leg.issue.full, tBack ≤ t.col →
        (T.side .issue i).pos t s = c.parent t.col z) ∧
      (∀ t ∈ Leg.arrive.full, t.col ≤ tEnter →
        (T.side .arrive i).pos t s = c.child t.col z)

/-- Alignment to the chart of a CW.Sweep. -/
def Tickets.Aperture (T : Tickets) (F : Wind) : Prop :=
  ∀ l, (l = .sail ∨ l = .issue) →
    ∀ i s, s ∈ abroad (some i) → ∀ t ∈ l.full, t.col ∈ apertureTime →
      (T.side l i).pos t s = ofSide (F t.col (aim ratio s))

open NominalLaunch

/-- With fixed Direct booking and given diagnosis, can issue tickets
for all of Side and a compatible aperture chart. -/
class CanSail [Early] [Nominal] [Routes] [Commission] [Direct] : Prop where
  booking {b v w : Wind} {c : Return.Chart} :
    Breeze b → Return.Diagnoses (Return.fee 269) Nominal.shore v w c →
    let u := Commission.rule.respond b (Commission.rule.recode c.inverse)
    ∃ T : Tickets, T.Ok ∧ T.Returns ∧ T.Sailed u b v w c ∧
      ∃ F, T.Aperture F ∧ Sweep u plans Routes.ramps b F

end StableCascade.PacketTravel

end

end OAI.MathematicalPhysics.NavierStokes
