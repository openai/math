module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Company
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.IrisTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.MarkerLow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Campaign

/-!
# Prize: the guest prescription

How the recipes are actually computed for using the transition waves
as the guest packet. The same operators in slightly expanded scope will
be used when opening the next annular region; so will the same optical
haze.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc

variable [Request] [Design] [Forecast]

/-- The recipe samples the zero-displacement guest waves. -/
@[instance_reducible]
def vehicle [E.Size] [Office] : Maker where
  make m h₀ y₀ h y := Office.single (Issue.recover m h₀ y₀ h y) 0 0

variable [E.Size] [Head.Flute]

namespace Issue
variable [Zoom] (i : Issue)

def captain : Score.Pilot (Fin (dim i.menu)) where
  ops := i.base.kit.harp.ops
  device := (Mic.Glocal i.base).device i i.haze
  zone := { i.base.plan.zone with gw := i.base.Weather i.ann }
  wt := i.base.plan.wt i.base.cost
  strict := i.base.plan.FineM
  guard := (Mic.Glocal i.base).guard i

def chordWave (t z : K) : Crown.Single (dim i.menu) seats :=
  ⟨i.captain.toPipe, i.seat t z⟩

/-- Seed on the new side in an annular migration. -/
def baton (e : EChi) (a : KV 3) : MP (Fin (dim i.menu)) :=
  i.parade e (a 0) (a 1)

end Issue

@[instance_reducible]
def prize : Office where
  geo i := i.chord
  move i := i.ride
  eye i := i.look
  single i := i.chordWave
  pilot i := i.captain
  haze i := {i.haze.χ, i.haze.s}

/-- Unpack the recipe (for transferring receipts to annular work). -/
class Entry [Office] : Prop where
  single [Zoom] (i : Issue) : Office.single i = i.chordWave
  pilot [Zoom] (i : Issue) : Office.pilot i = i.captain
  haze [Zoom] (i : Issue) : Office.haze i = {i.haze.χ, i.haze.s}

section
variable [Office] [Entry] [Zoom] (i : Issue) (t z : K)

theorem Entry.seed : (Office.single i t z).seed = i.seat t z := by
  rw [Entry.single]
  rfl

theorem Entry.play : (Office.single i t z).play = ∑ j, i.seat t z j := by
  simp only [Crown.Single.play, Entry.seed]

theorem Entry.receipt : (i.receipt t z).seed = ∑ j, i.seat t z j := by
  simp only [Issue.receipt, Entry.play]

end

private theorem same [Zoom] (i : Issue) :
    i.chordWave 0 0 = i.canon.chordWave 0 0 :=
  rfl

private theorem same_of_eq [Zoom] {i j : Issue} (e : i = j) :
    i.chordWave 0 0 ≍ j.chordWave 0 0 := by cases e; rfl

section
attribute [local instance] vehicle prize

theorem entry : Entry where
  single _ := rfl
  pilot _ := rfl
  haze _ := rfl

theorem company : Company where
  single {_} {i} h := (same i).trans (eq_of_heq (same_of_eq h.recover.symm))
  geo _ := rfl
  move _ := rfl
  eye _ := rfl

end
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.G.vehicle SmoothBranching.ADS.Ext.D.G.prize SmoothBranching.ADS.Ext.D.G.entry SmoothBranching.ADS.Ext.D.G.company

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
