module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Accounts
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wide
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sail
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SpotLit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.RShelf.RShelfWalk
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.ROvation.LagShelf
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Verse
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Court
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Day
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Pole
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
# Across the campaign

Computing the Maker's charge on a campaign wide enough for both
partners. Move horizontally to the clearance case to match absolute
salary. Transfer through slot growth and travel in the fare bill.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gozz

open LatticeModifications Supply Emission

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {v : Vista g K}

namespace Wage

private lemma shows (hv : v.OK) : v.plain.Shows v.clear 0 where
  visit := .inl ⟨rfl,rfl⟩
  safe := Vista.Safe.zero
  nonneg := le_rfl
  mono := monotone_const
  restores := Aero.Pole.fixes ⟨v.clear,hv.good,hv.split⟩ 0

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {w : Street g K L} {b : Estate w} {o : b.Payroll}
variable {x xy : Palette g.clock mainU} {Y : Col → g.clock.Color}

omit [Serre.Available] in
private lemma fold (cl : ∀ j, x.colors j = Y) (j a) :
    g.clock.fold v.clear.p (g.d.highFold 0) (x.colors j a) = Y a := by
  rw [cl,g.clock.fold_of_turn_zero]
  funext i; cases i <;> rfl

variable (w) (hv : v.OK)

abbrev floor (Y : Col → g.clock.Color) :=
  fun _ : MainIdx => g.plainLag (w.Q v.clear hv.good).scope 0 Y

variable {w}

abbrev money (b : Estate w) (Y : Col → g.clock.Color) (A B : Face)
    (c : Multiplier) (i : w.R.Pad mainU) :=
  (w.Q v.clear hv.good).rClaim (w.r _ _) (b.a _ _) (fun _ => c) A B (floor w hv Y) i

private lemma shelf
    (s : w.Sunny) (h : b.Comfort)
    (cl : ∀ j, x.colors j = Y)
    (range : ∀ a ∈ x.shape, g.d.Range g.clock v.clear.P (Y a))
    {A : Face} (spot : SpotLit mainU A x.toRamp)
    (ok : (County.absolute v.plain).Eligible mainU x.toRamp) (c : Multiplier) :
    (w.Q v.clear hv.good).RShelf (s.rOvation _ _).guide (b.a _ _) (.absolute v.plain)
      mainU (fun _ => c) x.toRamp A (floor w hv Y)
      (slotScale (g.clock.vol (v.r - g.d.highLag v.clear.p 0))) := by
  have berth := (shows hv).lit ok (fun j a _ => fold cl j a) range
  have landing : (w.Q v.clear hv.good).landing (.constant v.clear 0) x.toRamp =
      floor w hv Y := by
    funext j
    unfold Service.landing floor
    congr 1
    funext a
    rw [LongVisit.foldRamp_colors]
    exact fold cl j a
  rw [←landing]
  exact (s.rOvation _ _).lagShelf (s.theta _ _) (h _ _) berth rfl spot _

variable {i j : w.R.Pad mainU} {n : ℕ}

private lemma unary
    (near : b.NearAccounts o) (horiz : o.Horizontal)
    (paid : w.R.PaidAt v n x j)
    (cl : ∀ k, x.colors k = Y)
    (range : ∀ a ∈ x.shape, g.d.Range g.clock v.clear.P (Y a))
    (c d hd) :
    o.pay v c x j d hd (b.galaxy.orbit d hd).z =
      g.amp v.r • money hv b Y x.shape x.shape c j := by
  have gnd := near.cash v.clear hv.good (shows hv) paid c hv.good (fun k a _ => fold cl k a) range
  have e : b.galaxy.refund v.clear hv.good 0 = (b.galaxy.orbit _ _).z :=
    DetOrbit.refund_const _ _ 0
  have l : v.factor v.clear 0 = g.amp v.r := by simp [Vista.factor]
  rw [e] at gnd
  rw [horiz paid c d hd v.clear hv.good, ←l]
  exact gnd

open Lab

variable [Theme.GrowLaw] [CableKit] [BookLaw] [Price.InitialAPI]

/-- Compute the absolutely priced charge from the Maker payment. -/
theorem wide
    (s : w.Sunny) (h : b.Comfort) (near : b.NearAccounts o) (horiz : o.Horizontal)
    (e : w.R.Exercise v n x xy i j)
    (cx : ∀ k, x.colors k = Y) (cxy : ∀ k, xy.colors k = Y)
    (range : ∀ a ∈ xy.shape, g.d.Range g.clock v.clear.P (Y a))
    (c d hd) :
    o.wide v c x xy i j d hd (b.galaxy.orbit d hd).z =
      g.amp v.r • money hv b Y x.shape xy.shape c i := by
  have spot := SpotLit.full e.paid.pal.stars e.paid.pal.slots
  have noon := s.rUp.noon (c := .absolute v.plain) (U := mainU) e.paid.ok
  have wind : w.R.Breezy v :=
    ⟨fun {_ _} hz hx le {_} ne sub => noon.stretch hz hx le ne sub⟩
  have rx := fun a ha => range a (e.le.1 ha)
  have slot := shelf hv s h cx rx spot e.paid.eligible c
  have pair := shelf hv s h cxy range (spot.mono e.le) ⟨e.eligible,hv.plain⟩ c
  have tail := e.end_fits wind
  have expand : money hv b Y x.shape x.shape c j = money hv b Y x.shape xy.shape c j :=
    pair.expand s.law rfl slot tail e.paid.apt
  have pass : (w.R.line w.D v x xy i j).pull (money hv b Y x.shape xy.shape c j) =
      money hv b Y x.shape xy.shape c i :=
    pair.walk s.law e.apt tail (e.tempo.trans e.paid.tempo.symm).le
  change (w.R.line w.D v x xy i j).pull (o.pay v c x j d hd _) = _
  rw [unary hv near horiz e.paid cx rx c d hd,expand,←pass]
  rfl

end Wage
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gozz
