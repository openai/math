module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Mooring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Forecasting
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ArcherFletch

/-!
# Axial laboratory

ADS dann. With admission to a joint auction we have a suite of
machines (Station), also some special tests (Sonar for axial
movement; Stiff for resolving a balance). They are available
independently of stabilization choices; given a specific arm
we can do more (Gantry, Thaw).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Engine Engine.Microwave Engine.Kiln Campaign

variable [Request] [Design] [Forecast] [E.Size] [Socket]

section
variable [Zoom] {b : Book}

abbrev far (b : Book) := b.f * b.page.v 222.3

/-- The recording of axial movement on a walk, including
movement detected when the load changes. -/
structure Sonar (o : Office b) (e : Age) : Prop where
  fletch (l) {Y} : Legal o e Y → Fletch b (e.widths b) (axis o l Y)
  pan (l) {Y} : Legal o e Y → OnBeat b Y → Pan b (axis o l Y)
  real (l) {Y} : Legal o e Y → Whole b Y → RealWalk b (restJet (axis o l Y))
  arc (l) {Y : K → Page b} :
    (∀ u ∈ delta, Legal o e (Y u)) → Arc Y → ∀ p, Walk b p →
      ∀ a, Arc (fun u => axis o l (Y u) a p)
  lip (l) {Y Z q} : Legal o e Y → Legal o e Z → Price q (Y-Z) →
    ∀ p, Walk b p → ∀ a, Price (q - far b) (axis o l Y a p - axis o l Z a p)
  toggle {Y} : Legal o e Y → ∀ p, Walk b p → ∀ a,
    Price (backlog b) (axis o .full Y a p - axis o .second Y a p)
  shadow {Y} : Legal o e Y →
    ∀ p, Walk b p → b.ann.pocketChart p ∈ earlier b →
      ∀ a, Price (backlog b) (axis o .full Y a p - axis o .bare (shadow o Y) a p)
  exact {e'} (l) {Y Z r α} :
    Running b e' → Legal o e Y → Legal o e' Z →
    Border b r α → Within (aperture o.a r α) (Y - Z) →
    ∀ p, Walk b p → b.ann.pocketChart p ∉ aperture o.a r α →
      ∀ a, axis o l Y a p = axis o l Z a p
  gift {Y p} : Legal o e Y → Walk b p → ∀ a,
    Price (b.pay (Rung.steps b.page) 8)
      (axis o .second (restore o Y) a p - axis o .bare Y a p)

/-- Facilities during any shift. -/
structure ShiftStock (o : Office b) (z : Slip) (e : Age) : Prop where
  station : Station o z e
  daily : Forecasting o e
  security : Security o e
  stiff : Stiff o e
  sonar : Sonar o e

/-- Additional services from an arm. -/
structure Launch (o : Office b) (z : Slip) (Y₀ : Page b) : Prop where
  gantry : Gantry o z Y₀
  thaw : Thaw o Y₀
  point {p} : Walk b p → b.ann.pocketChart p ∈ fund o.a → ∀ a c,
    Price (peak z) (axis o .full Y₀ (a + Pi.single 1 c) p - axis o .full Y₀ a p)

end

class LabTheory [Charter] : Prop where
  shelter [Zoom] {i z o} : Office.Honest i z o → Shelter o.a
  yard [Zoom] {i z o} : Badge i z o → Yard o z
  shift [Zoom] {i z o e} : Badge i z o → Running (volume i) e → ShiftStock o z e
  identity [Zoom] {i z o s} : Badge i z o → Stable o s → o.Identity (reserve o s)
  boarded [Zoom] {i z o s bat k} : Mooring i z o s bat k → Boarded bat z o (reserve o s) k
  launch [Zoom] {i z o s bat k} : Mooring i z o s bat k → Launch o z (plate o k)

variable [Charter] [LabTheory] [Zoom] {i : G.Issue} {z : Slip} {o : Office (volume i)}

namespace Badge

export LabTheory (yard shift)
variable (h : Badge i z o)
include h

theorem shelter : Shelter o.a := h.yard.shelter

variable {e : Age} (r : Running (volume i) e)
include r

theorem radial : Radial o e := h.yard.radial r
theorem station : Station o z e := (h.shift r).station
theorem daily : Forecasting o e := (h.shift r).daily
theorem security : Security o e := (h.shift r).security
theorem stiff : Stiff o e := (h.shift r).stiff
theorem sonar : Sonar o e := (h.shift r).sonar

end Badge

namespace Mooring

export LabTheory (boarded launch)
variable {s bat k} (m : Mooring i z o s bat k)
include m

theorem gantry : Gantry o z (plate o k) := m.launch.gantry
theorem thaw : Thaw o (plate o k) := m.launch.thaw

theorem point {p} (hp : Walk (volume i) p) (funded : (volume i).ann.pocketChart p ∈ fund o.a)
    (a c) :
    Price (peak z) (axis o .full (plate o k) (a + Pi.single 1 c) p -
      axis o .full (plate o k) a p) :=
  m.launch.point hp funded a c

end Mooring

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
