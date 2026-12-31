module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldStages
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphRadial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Coords

/-!
# Merger parameters

Common parameters for both chambers. `BaseStation` and `BiSeries` hold
normalized limiting and prototype fields. `Stride` chooses a repetition
period, usually longer than a period of the initial regime, to use for
auxiliary constructions. `IField`, `EField` hold **actual** geometries
(for E still before passage; for I the exact vacuum solution), through a
time margin for each. As with `Run`, we represent series indexed by launch
number n (natural), with guarantees at least for all late enough n.

The `Chambers` provider just returns these fields in physical scales.
Consumers can invoke
providers using such a `Chambers`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

/-- Shared long stride. -/
class Stride where
  reps : ℕ
  pos : 0 < reps

def Stride.T [Stride] [BaseStation] : ℝ := Stride.reps * BaseStation.P

lemma Stride.T_pos [Stride] [BaseStation] [BaseOK] : 0 < Stride.T :=
  mul_pos (Nat.cast_pos.mpr Stride.pos) BaseOK.P_pos

/-- Fixed **local** settings in each chamber. -/
class BiGauge where
  i : V 4 → PDE.Ein.Settings
  e : V 4 → PDE.Ein.Settings

/-- Prototypes, with an expansion error target δ. In I we can use a
single prototype, taking launches on a tail. In E take a whole family:
we will work also beyond the time of the fold (fresher launch = better
tracker throughout this region). -/
class BiSeries where
  proto : V 4 → Mat 4 4
  e : ℕ → V 4 → Mat 4 4
  δ : ℕ → ℝ → ℝ

def BiSeries.i [BaseStation] [BiSeries] (n : ℕ) (p : V 4) : Mat 4 4 :=
  BiSeries.proto (tx (n * BaseStation.P) 0 + p)

/-- Stationary geometry choices for the expanding chamber.

* In A, Γ is the limiting horizon; in C take a fixed radius farther
  than stop and exterior-data margins.
* `src` is the pin (spatial location).
* By setting `clearance` we can require E gate choices to be within
  a desired radial distance from Γ. -/
class ECore where
  Γ : RadGraph
  src : ℝ → V 3
  clearance : ℝ

def ECore.K [ECore] : Set (V 4) :=
  {p | World.rim ≤ rad (sp p) ∧ ECore.Γ.gap p ≤ 0}

/-- Radius through which smooth vacuum will be obtained in chamber E
in the creased case. -/
def ECore.through [ECore] : ℝ := World.stop + ECore.clearance

class StopCore [ECore] : Prop where
  eq : ∀ z, ECore.Γ.r z = World.stop + 2 * ECore.clearance
  lt : World.stop + 2 * ECore.clearance < 0.2

/-- Actual fields in I (normalized plus drift). Margin: a small time
for which we can work before launch. -/
class IField where
  i : ℕ → V 4 → Mat 4 4
  c : ℕ → ℝ → ℝ
  margin : ℝ
  margin_pos : 0 < margin

def IField.phys [IField] (n : ℕ) : V 4 → Mat 4 4 :=
  contracting (IField.c n) (IField.i n)

/-- Actual normalized fields in E. Drift from I.
Time margin o for matching. -/
class EField where
  e : ℕ → V 4 → Mat 4 4
  o : ℝ
  o_pos : 0 < o
  gate : RadGraph
  width : ℝ

def EField.phys [EField] [IField] (n : ℕ) : V 4 → Mat 4 4 :=
  expanding (IField.c n) (EField.e n)

@[instance_reducible] def chamberPair
    [BaseStation] [BaseOK] [Stride] [IField] [EField] : Chambers where
  gi := IField.phys
  ge := EField.phys
  period := Stride.T
  o := EField.o
  period_pos := Stride.T_pos
  o_pos := EField.o_pos

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Merger] attribute [instance] SmoothBranching.chamberPair

/-- Regularity orders available for downstream gluing etc.
Input regularity provisions are made at `reserve`. -/
def Merger.order (r : ℕ) : ℕ := r + 11300

def Merger.reserve (r : ℕ) : ℕ := r + 12000

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
