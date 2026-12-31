module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Smear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAir
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCalendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear

/-!
# Renewal equation solver in an angular wake

Following the short evolution and aperture ideas of ADS:
in a part of the annular depth range, away from the angular aperture,
improve the equation. There's an even better target in a subregion
obtained by removing a piece at **both** low depth and in a (second)
aperture. One can combine short radial evolution with divergence
gluing; to confine the change to below a certain depth, in an angular
corridor, a Jacobi transport can go all the way around to the aperture.

The input abstracts the effective density; the remainder beyond the
bare density is Lipschitz with a gain, and we have a local divergence
estimate. Prices are zoom valuations (high is small).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false

set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo

open Ultra Stage.Scenario

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script] [Cast]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

local notation "z" => Calendar.slip 1
open Campaign Campaign.Smear

namespace Nebula

variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

/-- Depth window for the improvements. -/
def window : Window where
  b := hall.ann
  l := 0.16e-6 * (z).dial.W
  u := 9 * (y).dial.a
  dl := (z).dialPrices.W
  du := (y).dialPrices.a
  fee := (y).x / (y).page.v 210
  width := (y).x * c 99
  mv := (y).x * c 94
  mt d := 0.715 * d
  mx d := 1.14 * d
  my d := 0.727 * d

/-- Region where we ask for effective equation estimates. -/
def bronze : Set K4 :=
  {x | x ∈ window.zone ∧ ¬ (y).dial.Admit hall.ann 185 x}

/-- Subregion where we ask for stronger estimates. -/
def gold : Set K4 :=
  {x | x ∈ bronze ∧
    (Fuzzy (0.35 * (z).dial.Hdiam) (hall.level x) ∨ ¬ (z).dial.Admit hall.ann 400 x)}

def margin : ℝ := (z).x * c 200

/-- We only use the admittance side (`Fix`) of this sweep. -/
def sweep : Sweep window where
  shifts := Round (y).time.inherited (y).time.slow
  l' := 0
  t := 0
  t' := 8.5 * (y).dial.a
  p := 4 * (y).year.P 31
  q := 0

abbrev Fix : Bed → Prop := sweep.Fix

variable [TrayBed]

def base (h : Bed) : Bed := TrayBed.g + h
def extras (F : Bed → Bed) (h : Bed) : Bed := F h - bare hall.lam (base h)

/-- Effective density estimates for use inside the solver. -/
structure Oracle (F : Bed → Bed) : Prop where
  start (v x) : x ∈ bronze → Price (4.8 * (y).year.P 31) (F 0 v x)
  wx {h} (ha : Fix h) (v q d) : q ∈ hall.ann.pocketBand →
    hall.ann.pocketChart q ∈ bronze → ExactPrice d (q 2) →
    Hol (fun p : K × K4 => F h p.1 (hall.ann.pocketChart p.2))
      (disc window.mv v ×ˢ box (window.widths d) q)
  symm {h} (ha : Fix h) (v x) : x ∈ bronze → (F h v x).IsSymm
  deck {h} : Fix h → Deck sweep.shifts bronze (F h)
  lifts {h} : Fix h → LiftsOn (Function.uncurry (F h)) (Set.univ ×ˢ bronze)
  lip {h k} (ha : Fix h) (hb : Fix k) (p : ℝ) :
    (∀ v x, Price p (h v x - k v x)) →
    ∀ v x, x ∈ bronze →
      Price (min (20 * (z).year.P 31) (p + margin)) (extras F h v x - extras F k v x)
  recovery {h} (ha : Fix h) (v) (U : Set K4) (p q : ℝ) :
    U ⊆ bronze →
    (∀ x ∈ U, disc ((y).x * c 70) x ⊆ U) →
    (q = 20 * (z).year.P 2 ∨ (U ⊆ gold ∧ q = 20 * (z).year.P 31)) →
    (∀ x ∈ U, Price p (F h v x)) →
    ∀ x ∈ U, Price (min q (p + margin)) (EE.Spot.divDen (base h v) (F h v) x)

end Nebula

open Nebula

class Dynasty [TrayBed] : Prop where
  solve [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hm : Scenario.lane = .main)
      {F : Bed → Bed} (input : Oracle F) :
    ∃ h, Fix h ∧
      ∀ v x, 0.25e-6 * (z).dial.W ≤ hall.level x →
        hall.level x ≤ 3 * (y).dial.a → ¬ (y).dial.Admit hall.ann 145 x →
        Price (14 * (z).year.P 2) (F h v x) ∧
          ((0.39 * (z).dial.Hdiam ≤ hall.level x ∨ ¬ (z).dial.Admit hall.ann 392 x) →
            Price (14 * (z).year.P 31) (F h v x))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail
