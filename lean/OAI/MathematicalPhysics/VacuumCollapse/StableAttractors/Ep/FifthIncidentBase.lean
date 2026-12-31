module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePrint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketWindow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLF
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Base
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWitnessJet

/-!
# Print-patch geometry and low changes

Glue between conventions:

* Eulerian low prescription `LF`
* Centered aligned print geometry
* Branch glass in aligned chart
* Canon base and chart change
* Witness gauge

Physical scale squared (`Base.s`): use nominal + a prescription
linear on auxiliary increments; meant for infinitesimal calculations,
not general nonlinear compatibility.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth Fifth.Canon ER Packet

variable [Epoch] [Cur]

/-- Exponential factor in `phys0`. -/
def printScale (x : X 4) : ℝ := Real.exp (-2 * x 0)

/-- Variation of physical scale squared, as a fraction of nominal. -/
def printFraction (late : Bool) (i : ℤ) (l : LF) (x : X 4) : ℝ :=
  2 * ∫ t in (0 : ℝ)..x 0, Raw.z (l (fromPrint late i (X.cons t 0))).2.1 0

/-- Low ingredients in absolute aligned coordinates. -/
def glass (l : LF) : Glass :=
  viewGlass (metric l) (frozen l)

/-- Centered glass. -/
def printGlass (late : Bool) (i : ℤ) (l : LF) : Glass :=
  (glass l).move (vertexAt late i)

/-- Actual low geometry on a centered patch. -/
def printBase (late : Bool) (i : ℤ) (l : LF) : Base where
  g := (printGlass late i l).g
  s x := (1 + printFraction late i l x) * printScale x
  a := (printGlass late i l).fr.a
  lam := (printGlass late i l).fr.lam
  f := (printGlass late i l).fr.f

/-- Nominal base at the reference epoch. -/
def nom (late : Bool) : Base :=
  printBase late 0 0

/-- Variation due to an LF direction `l`. (All components of
`printBase` are affine on regular inputs.) -/
def dPrint (late : Bool) (i : ℤ) (l : LF) : Base :=
  Base.ofPack ((printBase late i l).pack - (printBase late i 0).pack)

/-- Metric variation in physical units, early only. -/
def dPhys (i : ℤ) (l : LF) : X 4 → Mat 4 :=
  (nom false).dPhys (dPrint false i l)

/-- Canonical metric variation of Sense, in physical units. -/
def canonPhys (i : ℤ) (l : LF) : X 4 → Mat 4 :=
  witCanonical (phys0 false) (dPhys i l) 0

/-- Vector field and constant scaling putting variations into canonical form. -/
def printFix (i : ℤ) (l : LF) : GFix where
  v := witChart (phys0 false) (dPhys i l)
  d := witScale (phys0 false) (dPhys i l) 0

/-- Change going into packet chart-back symbol. -/
def printChange (i : ℤ) (l : LF) : Change :=
  let c := printFix i l
  fun x => (c.v x, c.d + (dPrint false i l).s x / (nom false).s x)

theorem printFraction_zero (late : Bool) (i : ℤ) : printFraction late i 0 = 0 := by
  funext x
  change 2 * (∫ _t in (0 : ℝ)..x 0, (0 : ℝ)) = 0
  rw [intervalIntegral.integral_zero, mul_zero]

theorem nom_s (late : Bool) : (nom late).s = printScale := by
  funext x
  change (1 + printFraction late 0 0 x) * _ = _
  rw [printFraction_zero, Pi.zero_apply, add_zero, one_mul]

theorem nom_tensor (late : Bool) : tensor (nom late).g = print0 late := by
  have hv : vertexAt late 0 = vertex late := by
    simp only [vertexAt, mark_zero, add_zero, vertex]
  have hm : metric 0 = g0 := add_zero _
  funext x
  change tensor (pullTen chart (metric 0)) (x + vertexAt late 0) =
    aligned0 (x + vertex late)
  rw [hm, hv]
  rfl

theorem nom_phys (late : Bool) : (nom late).phys = phys0 late := by
  funext x
  rw [Base.phys, nom_s, nom_tensor]
  rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
